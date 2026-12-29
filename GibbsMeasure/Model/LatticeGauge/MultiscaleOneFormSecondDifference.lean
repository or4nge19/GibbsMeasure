/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneForm
public import GibbsMeasure.Mathlib.Analysis.Matrix.SecondDifference
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.MultiscaleWeight
public import GibbsMeasure.Model.LatticeGauge.MultiscaleProfile

/-!
# Second covariant differences at a background

For a unitary gauge field `U` on a lattice `X` with unit steps `e`, the covariant differences
`∇_ν = S_ν - 1` (`covariantStep`, `S_ν` the transported shift) do not commute; their second
differences are controlled by the covariant Laplacian `Δ_c = ∑_μ ∇_μᴴ ∇_μ` and commutators of
transported shifts, which are plaquette defects:

* `euclideanField_transportShift_comm_mulVec`, `norm_transportShift_comm_apply_le`: the forward
  commutator `([S_μ, S_ν] v)(x) = (U(x, μ) U(x + e μ, ν) - U(x, ν) U(x + e ν, μ)) v(y)`,
  `y = x + e μ + e ν`,
  of norm at most `‖U(∂p) - 1‖ ‖v(x + e μ + e ν)‖`, `p` the plaquette at `x` spanned by `μ` then
  `ν` (the backward commutator `[S_ν, S_μᴴ]` is `euclideanField_commutator_mulVec`);
* `sum_covariantStep_comm_eq`: `[Δ_c, ∇_ν] = ∑_μ (∇_μᴴ [S_μ, S_ν] - [S_ν, S_μᴴ] ∇_μ)`, each term
  with one difference on each side of a plaquette defect;
* `sum_sum_norm_covariantStep_mulVec_sq_eq`: the discrete Bochner identity
  (`Matrix.sum_sum_norm_mulVec_mulVec_sq_eq`) for the covariant differences,
  `∑_{μ ν} ‖∇_μ ∇_ν v‖² = ‖Δ_c v‖² + Re ∑_{ν μ} (⟨∇_μ ∇_ν v, [S_μ, S_ν] v⟩ -
  ⟨∇_ν v, [S_ν, S_μᴴ] ∇_μ v⟩)`;
* `abs_re_sum_covariantStep_comm_le`: its error term is at most
  `∑ (c(x) ‖∇∇ v(x)‖ ‖v(x + e μ + e ν)‖ + c(x - e μ) ‖∇_ν v(x)‖ ‖∇_μ v(x + e ν - e μ)‖)` for any
  bound `c` of the square holonomies `‖U(∂p) - 1‖` at the base site
  (`norm_star_dotProduct_le_sum_norm_euclideanField`: per-site Cauchy–Schwarz), and
  `abs_re_sum_covariantStep_comm_le_of_plaquette` its form at `c(x) = κ₀ ℓ(x)⁻²` for a background in
  the plaquette class on the torus.

The ordering of the commutator matters for the scales: at a background in the plaquette class
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, both error terms are of the order `κ₀ (‖∇∇ v‖ ℓ⁻² ‖v‖ + ℓ⁻² ‖∇ v‖²)`,
the order of `‖∇∇ v‖²` for `v = G λ` (`‖v‖ ~ ℓ² ‖λ‖`, `‖∇ v‖ ~ ℓ ‖λ‖`); writing `Δ_c` as
`2 - S_μ - S_μᴴ` instead would leave `κ₀ ℓ⁻² ‖∇ v‖ ‖v‖`, one power of `ℓ` too large. This is the
algebraic step toward the `L²` bounds of the second derivatives of the Green function, entries 4 and
6 of T. Bałaban, CMP 99 (1985), 389, (3.46), p. 398 (Theorem 3.3, p. 399).

**The weighted form (toward the weighted `L²` bound of the second differences):**
`sum_sum_star_covariantStep_mulVec_dotProduct_mulVec_eq`, for a Hermitian weight `W`,
`∑_{μ ν} ⟨∇_μ ∇_ν v, W ∇_μ ∇_ν v⟩ = ⟨Δ_c v, W Δ_c v⟩ + ∑_ν ⟨∇_ν v, [W, S_ν] Δ_c v⟩ +
∑_{ν μ} (⟨W ∇_μ ∇_ν v, [S_μ, S_ν] v⟩ + ⟨[S_μ, W] ∇_ν v, [S_μ, S_ν] v⟩ -
⟨∇_ν v, W [S_ν, S_μᴴ] ∇_μ v⟩) + ∑_{ν μ} ⟨∇_ν v, [S_μᴴ, W] ∇_μ ∇_ν v⟩`: the weight is inserted
between the factors, not conjugated through them, so a Lipschitz weight (`e^{2 t D}`, `D` a layer
distance with kinks) costs only first differences of the weight next to a difference of `v`;
conjugating `e^{tD}` through `∇∇` would leave a second difference of the weight times `v` itself,
one power of `ℓ` too large for entry 4 of (3.46).

At a site weight `W = diag(w(x))` (`section Weight`): `re_star_dotProduct_diagonal_mulVec_eq`
(`Re ⟨y, W y⟩ = ∑ w(x) ‖y(x)‖²`), the commutators `[W, S_ν]` and `[S_μᴴ, W]` as weight differences
(`euclideanField_diagonal_transportShift_comm_mulVec`,
`euclideanField_conjTranspose_transportShift_diagonal_comm`), and
`sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le`: the raw bound of `∑ w ‖∇∇ v‖²` by
`∑ w ‖Δ_c v‖²` plus terms that carry a weight difference next to a difference of `v` or a curvature
bound with one difference of `v` on each side.

**The scale form at an exponential weight** (`section WeightScale`, generic in the scale `s`):
`sum_sum_sum_norm_mul_abs_exp_sub_mul_norm_le`, `sum_sum_norm_mul_abs_exp_sub_mul_norm_le` and
`sum_sum_sum_curvature_exp_le` bound the three error groups of the raw bound by Young's inequality
at each site and reindexing; `sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le` assembles them:
`∑ w ‖∇∇ v‖² ≤ C₀ ∑ w ‖Δ_c v‖² + C₁ ∑ w s⁻² ‖∇ v‖² + C₂ ∑ w s⁻⁴ ‖v‖²` for `w = e^{2a}` with
explicit `C₀, C₁, C₂` in the step bound `η` of the weight, its ratio `θ`, the scale ratio `L`, the
plaquette constant `κ₀` and `d`.

**At a background in the plaquette class** (`section Torus`):
`sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_plaquette`, the scale form at `s = ℓ` on the
torus for a weight `e^{2a}`, `a` `t`-Lipschitz in the layer distance (`0 ≤ t ≤ 1/2`), with
`abs_exp_two_mul_sub_exp_two_mul_le` (`|e^{2a} - e^{2b}| ≤ 4 δ e^a e^b` for `|a - b| ≤ δ ≤ 1/2`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} {X : Type*} [AddCommGroup X] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The forward commutator is a plaquette defect**: for `w ∈ ℂ^κ`,
`‖U(x, μ) U(x + e μ, ν) w - U(x, ν) U(x + e ν, μ) w‖ ≤ ‖U(∂p) - 1‖ ‖w‖`, `p` the plaquette at `x`
spanned by `μ` then `ν` (`U(x, μ) U(x + e μ, ν) - U(x, ν) U(x + e ν, μ) = (U(∂p) - 1) U(x, ν)
U(x + e ν, μ)` and the last two factors are unitary). -/
theorem norm_transportShift_comm_apply_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (x : X) (μ ν : ι) (w : 𝔼) :
    ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼) w) -
        (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) w)‖ ≤
      ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖w‖ := by
  have hc : star (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) = 1 :=
    Unitary.star_mul_self_of_mem (U ⟨x + e ν, μ⟩).2
  have hf : star (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) = 1 :=
    Unitary.star_mul_self_of_mem (U ⟨x, ν⟩).2
  have hH : ((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) =
      (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼) *
        star (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) * star (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) := by
    simp only [squareHolonomy, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star]
  have hop : (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼) -
      (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) =
      (((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1) *
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼)) := by
    rw [hH, sub_mul, one_mul]
    congr 1
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (star (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼)), hf, one_mul,
      hc, mul_one]
  have hnorm : ‖(U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) w)‖ = ‖w‖ := by
    rw [Unitary.norm_map, Unitary.norm_map]
  calc ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼) w) -
        (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) w)‖
      = ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼) -
          (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) * (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼)) w‖ := rfl
    _ = ‖(((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1)
          ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) w))‖ := by rw [hop]; rfl
    _ ≤ ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ *
          ‖(U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼) w)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ * ‖w‖ := by
        rw [hnorm]

omit [AddCommGroup X] in
/-- **Per-site Cauchy–Schwarz**: `‖⟨w, z⟩‖ ≤ ∑_x ‖w(x)‖ ‖z(x)‖`, `w(x), z(x) ∈ ℂ^κ` the colour
fields at the site `x`. -/
theorem norm_star_dotProduct_le_sum_norm_euclideanField [Fintype X] (w z : X × κ → ℂ) :
    ‖star w ⬝ᵥ z‖ ≤ ∑ x, ‖euclideanField w x‖ * ‖euclideanField z x‖ := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
  have h : ∑ i, (star w) (x, i) * z (x, i) =
      inner ℂ (euclideanField w x) (euclideanField z x) := by
    simp only [euclideanField, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply,
      RCLike.star_def]
    exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h]
  exact norm_inner_le_norm _ _

section Fields

variable [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The forward commutator of two transported shifts**:
`([S_μ, S_ν] v)(x) = U(x, μ) U(x + e μ, ν) v(y) - U(x, ν) U(x + e ν, μ) v(y)`,
`y = x + e μ + e ν`. -/
theorem euclideanField_transportShift_comm_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (μ ν : ι) (v : X × κ → ℂ) (x : X) :
    euclideanField ((transportShift e U μ * transportShift e U ν -
        transportShift e U ν * transportShift e U μ) *ᵥ v) x =
      (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x + e μ + e ν))) -
        (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField v (x + e μ + e ν))) := by
  have hsub : ∀ w w' : X × κ → ℂ, euclideanField (w - w') x =
      euclideanField w x - euclideanField w' x := fun w w' ↦ by
    ext i
    simp [euclideanField]
  rw [sub_mulVec, hsub, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [euclideanField_transportShift_mulVec]
  rw [add_right_comm x (e ν) (e μ)]

end Fields

section Laplacian

variable [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The commutator of the covariant Laplacian with a covariant difference**:
`[Δ_c, ∇_ν] = ∑_μ (∇_μᴴ [S_μ, S_ν] - [S_ν, S_μᴴ] ∇_μ)`, `Δ_c = ∑_μ ∇_μᴴ ∇_μ`, `∇_μ = S_μ - 1`
(`Aᴴ A B - B Aᴴ A = Aᴴ (A B - B A) + (Aᴴ B - B Aᴴ) A`). -/
theorem sum_covariantStep_comm_eq (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (ν : ι) :
    (∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) * covariantStep e U ν -
        covariantStep e U ν * ∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ =
      ∑ μ, ((covariantStep e U μ)ᴴ * (transportShift e U μ * transportShift e U ν -
          transportShift e U ν * transportShift e U μ) -
        (transportShift e U ν * (transportShift e U μ)ᴴ -
          (transportShift e U μ)ᴴ * transportShift e U ν) * covariantStep e U μ) := by
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [covariantStep, conjTranspose_sub, conjTranspose_one]
  noncomm_ring

/-- **The discrete Bochner identity for the covariant differences**:
`∑_{μ ν} ‖∇_μ ∇_ν v‖² = ‖Δ_c v‖² + Re ∑_{ν μ} (⟨∇_μ ∇_ν v, [S_μ, S_ν] v⟩ -
⟨∇_ν v, [S_ν, S_μᴴ] ∇_μ v⟩)` (`Matrix.sum_sum_norm_mulVec_mulVec_sq_eq` with
`sum_covariantStep_comm_eq`). -/
theorem sum_sum_norm_covariantStep_mulVec_sq_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) :
    ∑ μ, ∑ ν, ∑ a, ‖(covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) a‖ ^ 2 =
      ∑ a, ‖((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) a‖ ^ 2 +
        RCLike.re (∑ ν, ∑ μ, (star (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) ⬝ᵥ
            ((transportShift e U μ * transportShift e U ν -
              transportShift e U ν * transportShift e U μ) *ᵥ v) -
          star (covariantStep e U ν *ᵥ v) ⬝ᵥ ((transportShift e U ν * (transportShift e U μ)ᴴ -
            (transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ (covariantStep e U μ *ᵥ v)))) := by
  have key (A C C' : Matrix (X × κ) (X × κ) ℂ) (w : X × κ → ℂ) :
      star w ⬝ᵥ ((Aᴴ * C - C' * A) *ᵥ v) =
        star (A *ᵥ w) ⬝ᵥ (C *ᵥ v) - star w ⬝ᵥ (C' *ᵥ (A *ᵥ v)) := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, star_mulVec,
      ← dotProduct_mulVec]
  rw [Matrix.sum_sum_norm_mulVec_mulVec_sq_eq (covariantStep e U) v]
  congr 2
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [sum_covariantStep_comm_eq, sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun μ _ ↦ key _ _ _ _

/-- **The commutator terms of the discrete Bochner identity at a background, raw form**: if every
square holonomy at `x` is within `c x` of `1`, the error term of
`sum_sum_norm_covariantStep_mulVec_sq_eq` is at most
`∑_{ν μ x} (c(x) ‖∇_μ ∇_ν v(x)‖ ‖v(x + e μ + e ν)‖ + c(x - e μ) ‖∇_ν v(x)‖ ‖∇_μ v(x + e ν - e μ)‖)`
(`norm_transportShift_comm_apply_le`, `norm_plaquetteDefect_le`): each term has one difference on
each side of a plaquette defect. -/
theorem abs_re_sum_covariantStep_comm_le (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    {c : X → ℝ} (hc : ∀ x μ ν,
      ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ c x)
    (v : X × κ → ℂ) :
    |RCLike.re (∑ ν, ∑ μ, (star (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) ⬝ᵥ
            ((transportShift e U μ * transportShift e U ν -
              transportShift e U ν * transportShift e U μ) *ᵥ v) -
          star (covariantStep e U ν *ᵥ v) ⬝ᵥ ((transportShift e U ν * (transportShift e U μ)ᴴ -
            (transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ (covariantStep e U μ *ᵥ v))))| ≤
      ∑ ν, ∑ μ, ∑ x, (c x * ‖euclideanField (covariantStep e U μ *ᵥ
          (covariantStep e U ν *ᵥ v)) x‖ * ‖euclideanField v (x + e μ + e ν)‖ +
        c (x - e μ) * ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖) := by
  refine (RCLike.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun ν _ ↦
    (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ ?_)))
  refine (norm_sub_le _ _).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ((norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
    (sum_le_sum fun x _ ↦ ?_)) ((norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
    (sum_le_sum fun x _ ↦ ?_))
  · rw [euclideanField_transportShift_comm_mulVec]
    have h := norm_transportShift_comm_apply_le e U x μ ν (euclideanField v (x + e μ + e ν))
    have h' := mul_le_mul_of_nonneg_right (hc x μ ν) (norm_nonneg (euclideanField v
      (x + e μ + e ν)))
    have h0 := norm_nonneg (euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x)
    calc _ ≤ ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ *
          (c x * ‖euclideanField v (x + e μ + e ν)‖) :=
          mul_le_mul_of_nonneg_left (h.trans h') h0
      _ = _ := by ring
  · rw [euclideanField_commutator_mulVec]
    have h := ((plaquetteDefect e U x μ ν).le_opNorm (euclideanField (covariantStep e U μ *ᵥ v)
      (x + e ν - e μ))).trans (mul_le_mul_of_nonneg_right ((norm_plaquetteDefect_le e U x μ ν).trans
        (hc (x - e μ) μ ν)) (norm_nonneg _))
    have h0 := norm_nonneg (euclideanField (covariantStep e U ν *ᵥ v) x)
    calc _ ≤ ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (c (x - e μ) * ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖) :=
          mul_le_mul_of_nonneg_left h h0
      _ = _ := by ring

/-- **The weighted discrete Bochner identity for the covariant differences**: for a Hermitian
weight `W`, `∑_{μ ν} ⟨∇_μ ∇_ν v, W ∇_μ ∇_ν v⟩ = ⟨Δ_c v, W Δ_c v⟩ + ∑_ν ⟨∇_ν v, [W, S_ν] Δ_c v⟩ +
∑_{ν μ} (⟨W ∇_μ ∇_ν v, [S_μ, S_ν] v⟩ + ⟨[S_μ, W] ∇_ν v, [S_μ, S_ν] v⟩ -
⟨∇_ν v, W [S_ν, S_μᴴ] ∇_μ v⟩) + ∑_{ν μ} ⟨∇_ν v, [S_μᴴ, W] ∇_μ ∇_ν v⟩`
(`Matrix.sum_sum_star_mulVec_mulVec_dotProduct_mulVec_eq` with `sum_covariantStep_comm_eq`; the
term `⟨∇_ν v, W ∇_μᴴ [S_μ, S_ν] v⟩` is moved across to `⟨∇_μ (W ∇_ν v), [S_μ, S_ν] v⟩`, so that
every curvature term has one difference on each side, as in
`sum_sum_norm_covariantStep_mulVec_sq_eq`, and the weight meets `v` only through commutators with a
transported shift). -/
theorem sum_sum_star_covariantStep_mulVec_dotProduct_mulVec_eq (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {W : Matrix (X × κ) (X × κ) ℂ} (hW : Wᴴ = W)
    (v : X × κ → ℂ) :
    ∑ μ, ∑ ν, star (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) ⬝ᵥ
        (W *ᵥ (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v))) =
      star ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) ⬝ᵥ
          (W *ᵥ ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v)) +
        ∑ ν, star (covariantStep e U ν *ᵥ v) ⬝ᵥ
          ((W * transportShift e U ν - transportShift e U ν * W) *ᵥ
            ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v)) +
        ∑ ν, ∑ μ, (star (W *ᵥ (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v))) ⬝ᵥ
            ((transportShift e U μ * transportShift e U ν -
              transportShift e U ν * transportShift e U μ) *ᵥ v) +
          star ((transportShift e U μ * W - W * transportShift e U μ) *ᵥ
            (covariantStep e U ν *ᵥ v)) ⬝ᵥ
            ((transportShift e U μ * transportShift e U ν -
              transportShift e U ν * transportShift e U μ) *ᵥ v) -
          star (covariantStep e U ν *ᵥ v) ⬝ᵥ (W *ᵥ
            ((transportShift e U ν * (transportShift e U μ)ᴴ -
              (transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ (covariantStep e U μ *ᵥ v)))) +
        ∑ ν, ∑ μ, star (covariantStep e U ν *ᵥ v) ⬝ᵥ
          (((transportShift e U μ)ᴴ * W - W * (transportShift e U μ)ᴴ) *ᵥ
            (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v))) := by
  have hWa (a : X × κ → ℂ) : star a ᵥ* W = star (W *ᵥ a) := by rw [star_mulVec, hW]
  have hmove (N S : Matrix (X × κ) (X × κ) ℂ) (hN : N = S - 1) (a z : X × κ → ℂ) :
      star a ⬝ᵥ (W *ᵥ (Nᴴ *ᵥ z)) =
        star (W *ᵥ (N *ᵥ a)) ⬝ᵥ z + star ((S * W - W * S) *ᵥ a) ⬝ᵥ z := by
    rw [dotProduct_mulVec, dotProduct_mulVec, hWa, ← star_mulVec, ← add_dotProduct, ← star_add]
    congr 2
    rw [hN]
    simp only [sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]
    abel
  have key (N S C C' : Matrix (X × κ) (X × κ) ℂ) (hN : N = S - 1) (a : X × κ → ℂ) :
      star a ⬝ᵥ (W *ᵥ ((Nᴴ * C - C' * N) *ᵥ v)) =
        star (W *ᵥ (N *ᵥ a)) ⬝ᵥ (C *ᵥ v) + star ((S * W - W * S) *ᵥ a) ⬝ᵥ (C *ᵥ v) -
          star a ⬝ᵥ (W *ᵥ (C' *ᵥ (N *ᵥ v))) := by
    rw [sub_mulVec, mulVec_sub, dotProduct_sub, ← mulVec_mulVec, hmove N S hN, ← mulVec_mulVec]
  rw [Matrix.sum_sum_star_mulVec_mulVec_dotProduct_mulVec_eq (covariantStep e U) W v]
  have h2 (ν : ι) : W * covariantStep e U ν - covariantStep e U ν * W =
      W * transportShift e U ν - transportShift e U ν * W := by
    simp only [covariantStep, mul_sub, sub_mul, mul_one, one_mul]
    abel
  have h4 (μ : ι) : (covariantStep e U μ)ᴴ * W - W * (covariantStep e U μ)ᴴ =
      (transportShift e U μ)ᴴ * W - W * (transportShift e U μ)ᴴ := by
    simp only [covariantStep, conjTranspose_sub, conjTranspose_one, mul_sub, sub_mul, mul_one,
      one_mul]
    abel
  simp only [h2, h4]
  congr 2
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [sum_covariantStep_comm_eq, sum_mulVec, mulVec_sum, dotProduct_sum]
  exact sum_congr rfl fun μ _ ↦ key _ _ _ _ rfl _

end Laplacian

/-- **The commutator terms at a background in the plaquette class**: on the torus `(ℤ/n)^ι`, if
every plaquette has `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` at its base site (the class of T. Bałaban,
CMP 99 (1985), 389, (3.35), read through the plaquettes), the error term of
`sum_sum_norm_covariantStep_mulVec_sq_eq` is at most
`∑ κ₀ (ℓ(x)⁻² ‖∇∇ v(x)‖ ‖v(x + e μ + e ν)‖ + ℓ(x - e μ)⁻² ‖∇_ν v(x)‖ ‖∇_μ v(x + e ν - e μ)‖)`
(`abs_re_sum_covariantStep_comm_le` at `c x = κ₀ ℓ(x)⁻²`; a square holonomy in the order `ν, μ` is
the inverse of the plaquette, `norm_squareHolonomy_sub_one_le_of_site`, and is `1` for `μ = ν`). -/
theorem abs_re_sum_covariantStep_comm_le_of_plaquette [Fintype ι] [LinearOrder ι] {n : ℕ}
    [NeZero n] [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (v : (ι → ZMod n) × κ → ℂ) :
    |RCLike.re (∑ ν, ∑ μ, (star (covariantStep (Pi.single · 1) U μ *ᵥ
            (covariantStep (Pi.single · 1) U ν *ᵥ v)) ⬝ᵥ
            ((transportShift (Pi.single · 1) U μ * transportShift (Pi.single · 1) U ν -
              transportShift (Pi.single · 1) U ν * transportShift (Pi.single · 1) U μ) *ᵥ v) -
          star (covariantStep (Pi.single · 1) U ν *ᵥ v) ⬝ᵥ
            ((transportShift (Pi.single · 1) U ν * (transportShift (Pi.single · 1) U μ)ᴴ -
              (transportShift (Pi.single · 1) U μ)ᴴ * transportShift (Pi.single · 1) U ν) *ᵥ
              (covariantStep (Pi.single · 1) U μ *ᵥ v))))| ≤
      ∑ ν, ∑ μ, ∑ x, (κ₀ / layerScale L k Ω x ^ 2 *
          ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ
            (covariantStep (Pi.single · 1) U ν *ᵥ v)) x‖ *
          ‖euclideanField v (x + Pi.single μ 1 + Pi.single ν 1)‖ +
        κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 *
          ‖euclideanField (covariantStep (Pi.single · 1) U ν *ᵥ v) x‖ *
          ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ v)
            (x + Pi.single ν 1 - Pi.single μ 1)‖) := by
  refine abs_re_sum_covariantStep_comm_le (Pi.single · 1) U
    (c := fun x ↦ κ₀ / layerScale L k Ω x ^ 2) (fun x μ ν ↦ ?_) v
  by_cases hμν : μ = ν
  · subst hμν
    have h1 : squareHolonomy (Pi.single · (1 : ZMod n)) U x μ μ = 1 := by
      simp [squareHolonomy]
    rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
    exact div_nonneg hκ₀ (sq_nonneg _)
  · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p) hμν

section Weight

variable [Fintype X] [DecidableEq X] [DecidableEq κ]

omit [AddCommGroup X] in
/-- **The form of a real site weight**: `Re ⟨y, W y⟩ = ∑_x w(x) ‖y(x)‖²` for the diagonal
`W = diag(w(x))` on `X × κ`. -/
theorem re_star_dotProduct_diagonal_mulVec_eq (w : X → ℝ) (y : X × κ → ℂ) :
    RCLike.re (star y ⬝ᵥ (diagonal (fun p : X × κ ↦ ((w p.1 : ℝ) : ℂ)) *ᵥ y)) =
      ∑ x, w x * ‖euclideanField y x‖ ^ 2 := by
  rw [dotProduct, Fintype.sum_prod_type, map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, mul_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec_diagonal, Pi.star_apply, RCLike.star_def, euclideanField, PiLp.toLp_apply]
  rw [mul_left_comm, RCLike.conj_mul]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  congr 1
  rw [← RCLike.ofReal_pow]
  exact RCLike.ofReal_re (K := ℂ) _

/-- **The commutator of a site weight with a transported shift**:
`([W, S_ν] v)(x) = (w(x) - w(x + e ν)) U(x, ν) v(x + e ν)` for `W = diag(w(x))`. -/
theorem euclideanField_diagonal_transportShift_comm_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : X → ℝ) (ν : ι) (v : X × κ → ℂ) (x : X) :
    euclideanField ((diagonal (fun p : X × κ ↦ ((w p.1 : ℝ) : ℂ)) * transportShift e U ν -
        transportShift e U ν * diagonal (fun p : X × κ ↦ ((w p.1 : ℝ) : ℂ))) *ᵥ v) x =
      (((w x - w (x + e ν) : ℝ)) : ℂ) •
        (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x + e ν)) := by
  have hsub : ∀ a b : X × κ → ℂ, euclideanField (a - b) x =
      euclideanField a x - euclideanField b x := fun a b ↦ by
    ext i
    simp [euclideanField]
  rw [sub_mulVec, hsub, ← mulVec_mulVec, ← mulVec_mulVec, euclideanField_diagonal_mulVec,
    euclideanField_transportShift_mulVec, euclideanField_transportShift_mulVec,
    euclideanField_diagonal_mulVec, map_smul, Complex.ofReal_sub, sub_smul]

/-- **The commutator of a site weight with an adjoint transported shift**:
`([S_μᴴ, W] z)(x) = (w(x - e μ) - w(x)) U(x - e μ, μ)⋆ z(x - e μ)` for `W = diag(w(x))`. -/
theorem euclideanField_conjTranspose_transportShift_diagonal_comm (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : X → ℝ) (μ : ι) (z : X × κ → ℂ) (x : X) :
    euclideanField (((transportShift e U μ)ᴴ * diagonal (fun p : X × κ ↦ ((w p.1 : ℝ) : ℂ)) -
        diagonal (fun p : X × κ ↦ ((w p.1 : ℝ) : ℂ)) * (transportShift e U μ)ᴴ) *ᵥ z) x =
      (((w (x - e μ) - w x : ℝ)) : ℂ) •
        star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField z (x - e μ)) := by
  have hsub : ∀ a b : X × κ → ℂ, euclideanField (a - b) x =
      euclideanField a x - euclideanField b x := fun a b ↦ by
    ext i
    simp [euclideanField]
  rw [sub_mulVec, hsub, ← mulVec_mulVec, ← mulVec_mulVec,
    euclideanField_conjTranspose_transportShift_mulVec, euclideanField_diagonal_mulVec,
    euclideanField_diagonal_mulVec, euclideanField_conjTranspose_transportShift_mulVec, map_smul,
    Complex.ofReal_sub, sub_smul]

variable [Fintype ι] in
/-- **The weighted second covariant differences at a background, raw form**: for a site weight
`w ≥ 0` and any bound `c` of the square holonomies at the base site,
`∑_{μ ν x} w(x) ‖∇_μ ∇_ν v(x)‖² ≤ ∑_x w(x) ‖Δ_c v(x)‖² + ∑ ‖∇_ν v(x)‖ |w(x) - w(x + e ν)|
‖Δ_c v(x + e ν)‖ + ∑ ((w(x) ‖∇_μ ∇_ν v(x)‖ + |w(x) - w(x + e μ)| ‖∇_ν v(x + e μ)‖) c(x)
‖v(x + e μ + e ν)‖ + ‖∇_ν v(x)‖ w(x) c(x - e μ) ‖∇_μ v(x + e ν - e μ)‖) + ∑ ‖∇_ν v(x)‖
|w(x - e μ) - w(x)| ‖∇_μ ∇_ν v(x - e μ)‖` (the real part of
`sum_sum_star_covariantStep_mulVec_dotProduct_mulVec_eq` at `W = diag(w)`, each term by per-site
Cauchy–Schwarz). Every term but the first carries either a difference of the weight next to a
difference of `v`, or a curvature bound `c` with one difference of `v` on each side. -/
theorem sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {c : X → ℝ}
    (hc : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ c x)
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (v : X × κ → ℂ) :
    ∑ μ, ∑ ν, ∑ x, w x *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 ≤
      ∑ x, w x * ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) x‖ ^ 2 +
      ∑ ν, ∑ x, ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ * (|w x - w (x + e ν)| *
        ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) (x + e ν)‖) +
      ∑ ν, ∑ μ, ∑ x, ((w x *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ +
          |w x - w (x + e μ)| * ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖) *
            (c x * ‖euclideanField v (x + e μ + e ν)‖) +
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (w x * (c (x - e μ) * ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖))) +
      ∑ ν, ∑ μ, ∑ x, ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ * (|w (x - e μ) - w x| *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) := by
  obtain ⟨W, hWdef⟩ : ∃ W : Matrix (X × κ) (X × κ) ℂ,
      W = diagonal (fun p : X × κ ↦ ((w p.1 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hW : Wᴴ = W := by
    rw [hWdef, diagonal_conjTranspose]
    congr 1
    funext p
    exact Complex.conj_ofReal _
  have hneg (z : X × κ → ℂ) (x : X) : euclideanField (-z) x = -euclideanField z x := by
    ext i
    simp [euclideanField]
  have hWv (z : X × κ → ℂ) (x : X) : ‖euclideanField (W *ᵥ z) x‖ = w x * ‖euclideanField z x‖ := by
    rw [hWdef, euclideanField_diagonal_mulVec, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw x)]
  have hCv (μ ν : ι) (x : X) : ‖euclideanField ((transportShift e U μ * transportShift e U ν -
      transportShift e U ν * transportShift e U μ) *ᵥ v) x‖ ≤
        c x * ‖euclideanField v (x + e μ + e ν)‖ := by
    rw [euclideanField_transportShift_comm_mulVec]
    exact (norm_transportShift_comm_apply_le e U x μ ν _).trans
      (mul_le_mul_of_nonneg_right (hc x μ ν) (norm_nonneg _))
  have hL : ∑ μ, ∑ ν, ∑ x, w x *
      ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 =
      RCLike.re (∑ μ, ∑ ν, star (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) ⬝ᵥ
        (W *ᵥ (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)))) := by
    rw [map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [hWdef, re_star_dotProduct_diagonal_mulVec_eq]
  have hA : RCLike.re (star ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) ⬝ᵥ
      (W *ᵥ ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v))) =
      ∑ x, w x *
        ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) x‖ ^ 2 := by
    rw [hWdef, re_star_dotProduct_diagonal_mulVec_eq]
  have hB : ‖∑ ν, star (covariantStep e U ν *ᵥ v) ⬝ᵥ
      ((W * transportShift e U ν - transportShift e U ν * W) *ᵥ
        ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v))‖ ≤
      ∑ ν, ∑ x, ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ * (|w x - w (x + e ν)| *
        ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v)
          (x + e ν)‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ν _ ↦ ?_)
    refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
      (sum_le_sum fun x _ ↦ le_of_eq ?_)
    rw [hWdef, euclideanField_diagonal_transportShift_comm_mulVec, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, Unitary.norm_map]
  have hC : ‖∑ ν, ∑ μ, (star (W *ᵥ (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v))) ⬝ᵥ
            ((transportShift e U μ * transportShift e U ν -
              transportShift e U ν * transportShift e U μ) *ᵥ v) +
          star ((transportShift e U μ * W - W * transportShift e U μ) *ᵥ
            (covariantStep e U ν *ᵥ v)) ⬝ᵥ
            ((transportShift e U μ * transportShift e U ν -
              transportShift e U ν * transportShift e U μ) *ᵥ v) -
          star (covariantStep e U ν *ᵥ v) ⬝ᵥ (W *ᵥ
            ((transportShift e U ν * (transportShift e U μ)ᴴ -
              (transportShift e U μ)ᴴ * transportShift e U ν) *ᵥ
                (covariantStep e U μ *ᵥ v))))‖ ≤
      ∑ ν, ∑ μ, ∑ x, ((w x *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ +
          |w x - w (x + e μ)| * ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖) *
            (c x * ‖euclideanField v (x + e μ + e ν)‖) +
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (w x * (c (x - e μ) *
            ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖))) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ν _ ↦ (norm_sum_le _ _).trans
      (sum_le_sum fun μ _ ↦ ?_))
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [add_mul, sum_add_distrib]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
        (sum_le_sum fun x _ ↦ ?_)
      rw [hWv]
      exact mul_le_mul_of_nonneg_left (hCv μ ν x) (mul_nonneg (hw x) (norm_nonneg _))
    · refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
        (sum_le_sum fun x _ ↦ ?_)
      rw [← neg_sub (W * transportShift e U μ), neg_mulVec, hneg, norm_neg, hWdef,
        euclideanField_diagonal_transportShift_comm_mulVec, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, Unitary.norm_map]
      exact mul_le_mul_of_nonneg_left (hCv μ ν x) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    · refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
        (sum_le_sum fun x _ ↦ ?_)
      rw [hWv, euclideanField_commutator_mulVec]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hw x)) (norm_nonneg _)
      exact ((plaquetteDefect e U x μ ν).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_plaquetteDefect_le e U x μ ν).trans (hc (x - e μ) μ ν)) (norm_nonneg _))
  have hD : ‖∑ ν, ∑ μ, star (covariantStep e U ν *ᵥ v) ⬝ᵥ
      (((transportShift e U μ)ᴴ * W - W * (transportShift e U μ)ᴴ) *ᵥ
        (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)))‖ ≤
      ∑ ν, ∑ μ, ∑ x, ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ * (|w (x - e μ) - w x| *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ν _ ↦ (norm_sum_le _ _).trans
      (sum_le_sum fun μ _ ↦ ?_))
    refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans
      (sum_le_sum fun x _ ↦ le_of_eq ?_)
    rw [hWdef, euclideanField_conjTranspose_transportShift_diagonal_comm, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, ← Unitary.coe_star, Unitary.norm_map]
  rw [hL, sum_sum_star_covariantStep_mulVec_dotProduct_mulVec_eq e U hW v, map_add, map_add,
    map_add, hA]
  exact add_le_add (add_le_add (add_le_add le_rfl ((RCLike.re_le_norm _).trans hB))
    ((RCLike.re_le_norm _).trans hC)) ((RCLike.re_le_norm _).trans hD)

end Weight

section WeightScale

variable [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The weight differences next to a second difference, at an exponential weight**: if the
weight `w = e^{2a}` moves across a step by at most `η s(x)⁻¹ e^{a(x)} e^{a(x + e μ)}` and
`s(x)⁻¹ ≤ L s(x + e μ)⁻¹`, the last group of `sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le`,
`∑ ‖∇_ν v(x)‖ |w(x - e μ) - w(x)| ‖∇_μ ∇_ν v(x - e μ)‖`, is at most
`¼ ∑ w ‖∇∇ v‖² + (η L)² d ∑ w s⁻² ‖∇ v‖²` (Young's inequality at each site, one half of the
product carrying `s⁻¹`; the second sum reindexed by `x ↦ x - e μ`). -/
theorem sum_sum_sum_norm_mul_abs_exp_sub_mul_norm_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {η L : ℝ} (hη : 0 ≤ η)
    (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (v : X × κ → ℂ) :
    ∑ ν, ∑ μ, ∑ x, ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
        (|Real.exp (2 * a (x - e μ)) - Real.exp (2 * a x)| *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) ≤
      1 / 4 * ∑ μ, ∑ ν, ∑ x, Real.exp (2 * a x) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 +
        (η * L) ^ 2 * Fintype.card ι * ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 := by
  have young (p q : ℝ) : p * q ≤ p ^ 2 + q ^ 2 / 4 := by nlinarith [sq_nonneg (p - q / 2)]
  have hE2 (y : X) : Real.exp (2 * a y) = Real.exp (a y) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hpt (ν μ : ι) (x : X) : ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
      (|Real.exp (2 * a (x - e μ)) - Real.exp (2 * a x)| *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) ≤
      (η * L) ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2) +
        Real.exp (2 * a (x - e μ)) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖ ^ 2 /
            4 := by
    have h1 := hdw (x - e μ) μ
    have h2 := hsL (x - e μ) μ
    rw [sub_add_cancel] at h1 h2
    have hA := norm_nonneg (euclideanField (covariantStep e U ν *ᵥ v) x)
    have hB := norm_nonneg
      (euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ))
    have hEE := mul_pos (Real.exp_pos (a (x - e μ))) (Real.exp_pos (a x))
    calc ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (|Real.exp (2 * a (x - e μ)) - Real.exp (2 * a x)| *
            ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖)
        ≤ ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (η * (L * (s x)⁻¹) * (Real.exp (a (x - e μ)) * Real.exp (a x)) *
            ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hB) hA
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hη) hEE.le)
      _ = (η * L * (Real.exp (a x) * (s x)⁻¹ * ‖euclideanField (covariantStep e U ν *ᵥ v) x‖)) *
          (Real.exp (a (x - e μ)) *
            ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) := by
          ring
      _ ≤ (η * L * (Real.exp (a x) * (s x)⁻¹ *
            ‖euclideanField (covariantStep e U ν *ᵥ v) x‖)) ^ 2 +
          (Real.exp (a (x - e μ)) *
            ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖) ^ 2 /
              4 := young _ _
      _ = _ := by
          rw [hE2 x, hE2 (x - e μ)]
          ring
  have hre (ν μ : ι) : ∑ x, Real.exp (2 * a (x - e μ)) *
      ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖ ^ 2 / 4 =
      ∑ x, Real.exp (2 * a x) *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 / 4 :=
    Fintype.sum_equiv (Equiv.subRight (e μ)) _ _ fun _ ↦ rfl
  have hd (f : ι → ℝ) : ∑ ν, ∑ _μ : ι, f ν = Fintype.card ι * ∑ ν, f ν := by
    rw [mul_sum]
    exact sum_congr rfl fun ν _ ↦ by rw [sum_const, card_univ, nsmul_eq_mul]
  calc _ ≤ ∑ ν, ∑ μ, ∑ x, ((η * L) ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2) +
        Real.exp (2 * a (x - e μ)) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) (x - e μ)‖ ^ 2 /
            4) :=
        sum_le_sum fun ν _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hpt ν μ x
    _ = (η * L) ^ 2 * Fintype.card ι * ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 +
        1 / 4 * ∑ μ, ∑ ν, ∑ x, Real.exp (2 * a x) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 := by
        simp only [sum_add_distrib, hre]
        rw [hd (fun ν ↦ ∑ x, (η * L) ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2)), sum_comm (s := univ) (t := univ)
          (f := fun ν μ ↦ ∑ x, Real.exp (2 * a x) *
            ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 / 4)]
        simp only [← mul_sum, ← sum_div]
        ring
    _ = _ := add_comm _ _

/-- **The weight differences next to the Laplacian, at an exponential weight**: under the step
bound `|w(x) - w(x + e ν)| ≤ η s(x)⁻¹ e^{a(x)} e^{a(x + e ν)}` of the weight `w = e^{2a}`, the
second group of `sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le`, for any field `z` in the place of
`Δ_c v`, is `∑ ‖∇_ν v(x)‖ |w(x) - w(x + e ν)| ‖z(x + e ν)‖ ≤
(η/2) ∑ w s⁻² ‖∇ v‖² + (η/2) d ∑ w ‖z‖²` (`2 p q ≤ p² + q²` at each site; the second sum
reindexed by `x ↦ x + e ν`). -/
theorem sum_sum_norm_mul_abs_exp_sub_mul_norm_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (v z : X × κ → ℂ) :
    ∑ ν, ∑ x, ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
        (|Real.exp (2 * a x) - Real.exp (2 * a (x + e ν))| * ‖euclideanField z (x + e ν)‖) ≤
      η / 2 * ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 +
        η / 2 * Fintype.card ι * ∑ x, Real.exp (2 * a x) * ‖euclideanField z x‖ ^ 2 := by
  have hE2 (y : X) : Real.exp (2 * a y) = Real.exp (a y) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hpt (ν : ι) (x : X) : ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
      (|Real.exp (2 * a x) - Real.exp (2 * a (x + e ν))| * ‖euclideanField z (x + e ν)‖) ≤
      η / 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2) +
        η / 2 * (Real.exp (2 * a (x + e ν)) * ‖euclideanField z (x + e ν)‖ ^ 2) := by
    have hA := norm_nonneg (euclideanField (covariantStep e U ν *ᵥ v) x)
    have hB := norm_nonneg (euclideanField z (x + e ν))
    have hyo := two_mul_le_add_sq (Real.exp (a x) * (s x)⁻¹ *
      ‖euclideanField (covariantStep e U ν *ᵥ v) x‖) (Real.exp (a (x + e ν)) *
        ‖euclideanField z (x + e ν)‖)
    calc ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (|Real.exp (2 * a x) - Real.exp (2 * a (x + e ν))| * ‖euclideanField z (x + e ν)‖)
        ≤ ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e ν))) *
            ‖euclideanField z (x + e ν)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hdw x ν) hB) hA
      _ = η / 2 * (2 * (Real.exp (a x) * (s x)⁻¹ *
            ‖euclideanField (covariantStep e U ν *ᵥ v) x‖) *
          (Real.exp (a (x + e ν)) * ‖euclideanField z (x + e ν)‖)) := by ring
      _ ≤ η / 2 * ((Real.exp (a x) * (s x)⁻¹ *
            ‖euclideanField (covariantStep e U ν *ᵥ v) x‖) ^ 2 +
          (Real.exp (a (x + e ν)) * ‖euclideanField z (x + e ν)‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hyo (by positivity)
      _ = _ := by
          rw [hE2 x, hE2 (x + e ν)]
          ring
  have hre (ν : ι) : ∑ x, η / 2 * (Real.exp (2 * a (x + e ν)) * ‖euclideanField z (x + e ν)‖ ^ 2) =
      ∑ x, η / 2 * (Real.exp (2 * a x) * ‖euclideanField z x‖ ^ 2) :=
    Fintype.sum_equiv (Equiv.addRight (e ν)) _ _ fun _ ↦ rfl
  calc _ ≤ ∑ ν, ∑ x, (η / 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2) +
        η / 2 * (Real.exp (2 * a (x + e ν)) * ‖euclideanField z (x + e ν)‖ ^ 2)) :=
        sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦ hpt ν x
    _ = _ := by
        simp only [sum_add_distrib, hre, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        ring

/-- **The curvature terms at an exponential weight and the plaquette scale**: with the curvature
bound `c(x) = κ₀ s(x)⁻²`, the weight `w = e^{2a}` moving across a step by at most
`η s(x)⁻¹ e^{a(x)} e^{a(x + e μ)}` and by at most the factor `θ` in either direction, and
`s(x)⁻¹ ≤ L s(x + e μ)⁻¹`, the third group of `sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le` is
at most `¼ ∑ w ‖∇∇ v‖² + (η κ₀ + κ₀ + κ₀ θ²) L² d / 2 ∑ w s⁻² ‖∇ v‖² +
(κ₀² + η κ₀ / 2) θ² L⁸ d² ∑ w s⁻⁴ ‖v‖²` (Young's inequality at each site; the scales and weights
of the neighbours `x + e μ`, `x + e μ + e ν`, `x + e ν - e μ` compared with those of `x`; each sum
reindexed). -/
theorem sum_sum_sum_curvature_exp_le (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    {s a : X → ℝ} {η κ₀ θ L : ℝ} (hη : 0 ≤ η) (hκ₀ : 0 ≤ κ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L)
    (hs : ∀ x, 0 < s x) (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (v : X × κ → ℂ) :
    ∑ ν, ∑ μ, ∑ x, ((Real.exp (2 * a x) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ +
          |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| *
            ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖) *
            (κ₀ * (s x)⁻¹ ^ 2 * ‖euclideanField v (x + e μ + e ν)‖) +
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (Real.exp (2 * a x) * (κ₀ * (s (x - e μ))⁻¹ ^ 2 *
            ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖))) ≤
      1 / 4 * ∑ μ, ∑ ν, ∑ x, Real.exp (2 * a x) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 +
        (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2 *
          ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
            ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 +
        (κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2 *
          ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField v x‖ ^ 2 := by
  have key : ∀ w w' E E' si sp d2 dw d1' V d1 d1z : ℝ, w = E ^ 2 → w' = E' ^ 2 → 0 ≤ si →
      0 ≤ d1' → 0 ≤ V → dw ≤ η * si * (E * E') →
      (w * d2 + dw * d1') * (κ₀ * si ^ 2 * V) + d1 * (w * (κ₀ * sp ^ 2 * d1z)) ≤
        1 / 4 * (w * d2 ^ 2) + (κ₀ ^ 2 + η * κ₀ / 2) * (w * si ^ 4 * V ^ 2) +
          η * κ₀ / 2 * (w' * si ^ 2 * d1' ^ 2) + κ₀ / 2 * (w * sp ^ 2 * d1 ^ 2) +
          κ₀ / 2 * (w * sp ^ 2 * d1z ^ 2) := by
    intro w w' E E' si sp d2 dw d1' V d1 d1z hw hw' hsi hd1' hV hdw'
    subst hw hw'
    have h1 := sq_nonneg (E * d2 / 2 - κ₀ * E * si ^ 2 * V)
    have h2 := mul_nonneg (mul_nonneg hη hκ₀) (sq_nonneg (E' * si * d1' - E * si ^ 2 * V))
    have h3 := mul_nonneg (mul_nonneg hκ₀ (mul_nonneg (sq_nonneg E) (sq_nonneg sp)))
      (sq_nonneg (d1 - d1z))
    have h4 := mul_nonneg (sub_nonneg.2 hdw') (mul_nonneg (mul_nonneg hd1' (mul_nonneg hκ₀
      (sq_nonneg si))) hV)
    nlinarith [h1, h2, h3, h4]
  have hE2 (y : X) : Real.exp (2 * a y) = Real.exp (a y) ^ 2 := by
    rw [sq, ← Real.exp_add, two_mul]
  have hpt (ν μ : ι) (x : X) : ((Real.exp (2 * a x) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ +
          |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| *
            ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖) *
            (κ₀ * (s x)⁻¹ ^ 2 * ‖euclideanField v (x + e μ + e ν)‖) +
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ *
          (Real.exp (2 * a x) * (κ₀ * (s (x - e μ))⁻¹ ^ 2 *
            ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖))) ≤
      1 / 4 * (Real.exp (2 * a x) *
          ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2) +
        (κ₀ ^ 2 + η * κ₀ / 2) * (θ ^ 2 * L ^ 8 * (Real.exp (2 * a (x + e μ + e ν)) *
          (s (x + e μ + e ν))⁻¹ ^ 4 * ‖euclideanField v (x + e μ + e ν)‖ ^ 2)) +
        η * κ₀ / 2 * (L ^ 2 * (Real.exp (2 * a (x + e μ)) * (s (x + e μ))⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ^ 2)) +
        κ₀ / 2 * (L ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2)) +
        κ₀ / 2 * (θ ^ 2 * L ^ 2 * (Real.exp (2 * a (x + e ν - e μ)) *
          (s (x + e ν - e μ))⁻¹ ^ 2 *
            ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ ^ 2)) := by
    have hx' := hsL x μ
    have hy := hsL (x + e μ) ν
    have hp := hsL (x - e μ) μ
    have hz := hsL (x - e μ) ν
    have hEx' := (hE x μ).1
    have hEy := (hE (x + e μ) ν).1
    have hEp := (hE (x - e μ) μ).2
    have hEz := (hE (x - e μ) ν).1
    rw [sub_add_cancel] at hp hEp
    rw [← add_sub_right_comm] at hz hEz
    have hw2 : Real.exp (2 * a x) ≤ θ ^ 2 * Real.exp (2 * a (x + e μ + e ν)) :=
      calc Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) := hEx'
        _ ≤ θ * (θ * Real.exp (2 * a (x + e μ + e ν))) := mul_le_mul_of_nonneg_left hEy hθ
        _ = θ ^ 2 * Real.exp (2 * a (x + e μ + e ν)) := by ring
    have hwz : Real.exp (2 * a x) ≤ θ ^ 2 * Real.exp (2 * a (x + e ν - e μ)) :=
      calc Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x - e μ)) := hEp
        _ ≤ θ * (θ * Real.exp (2 * a (x + e ν - e μ))) := mul_le_mul_of_nonneg_left hEz hθ
        _ = θ ^ 2 * Real.exp (2 * a (x + e ν - e μ)) := by ring
    have hs2 : (s x)⁻¹ ≤ L ^ 2 * (s (x + e μ + e ν))⁻¹ :=
      calc (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹ := hx'
        _ ≤ L * (L * (s (x + e μ + e ν))⁻¹) := mul_le_mul_of_nonneg_left hy hL
        _ = L ^ 2 * (s (x + e μ + e ν))⁻¹ := by ring
    have hsx := (inv_pos.2 (hs x)).le
    have hsp := (inv_pos.2 (hs (x - e μ))).le
    have rA : Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField v (x + e μ + e ν)‖ ^ 2 ≤
        θ ^ 2 * L ^ 8 * (Real.exp (2 * a (x + e μ + e ν)) * (s (x + e μ + e ν))⁻¹ ^ 4 *
          ‖euclideanField v (x + e μ + e ν)‖ ^ 2) := by
      have h4 : (s x)⁻¹ ^ 4 ≤ (L ^ 2 * (s (x + e μ + e ν))⁻¹) ^ 4 := pow_le_pow_left₀ hsx hs2 4
      calc Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField v (x + e μ + e ν)‖ ^ 2
          ≤ (θ ^ 2 * Real.exp (2 * a (x + e μ + e ν))) * (L ^ 2 * (s (x + e μ + e ν))⁻¹) ^ 4 *
            ‖euclideanField v (x + e μ + e ν)‖ ^ 2 := by gcongr
        _ = _ := by ring
    have rB : Real.exp (2 * a (x + e μ)) * (s x)⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ^ 2 ≤
        L ^ 2 * (Real.exp (2 * a (x + e μ)) * (s (x + e μ))⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ^ 2) := by
      have h2 : (s x)⁻¹ ^ 2 ≤ (L * (s (x + e μ))⁻¹) ^ 2 := pow_le_pow_left₀ hsx hx' 2
      calc _ ≤ Real.exp (2 * a (x + e μ)) * (L * (s (x + e μ))⁻¹) ^ 2 *
            ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ^ 2 := by gcongr
        _ = _ := by ring
    have rC : Real.exp (2 * a x) * (s (x - e μ))⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 ≤
        L ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2) := by
      have h2 : (s (x - e μ))⁻¹ ^ 2 ≤ (L * (s x)⁻¹) ^ 2 := pow_le_pow_left₀ hsp hp 2
      calc _ ≤ Real.exp (2 * a x) * (L * (s x)⁻¹) ^ 2 *
            ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 := by gcongr
        _ = _ := by ring
    have rD : Real.exp (2 * a x) * (s (x - e μ))⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ ^ 2 ≤
        θ ^ 2 * L ^ 2 * (Real.exp (2 * a (x + e ν - e μ)) * (s (x + e ν - e μ))⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ ^ 2) := by
      have h2 : (s (x - e μ))⁻¹ ^ 2 ≤ (L * (s (x + e ν - e μ))⁻¹) ^ 2 :=
        pow_le_pow_left₀ hsp hz 2
      calc _ ≤ (θ ^ 2 * Real.exp (2 * a (x + e ν - e μ))) * (L * (s (x + e ν - e μ))⁻¹) ^ 2 *
            ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ ^ 2 := by gcongr
        _ = _ := by ring
    have K := key (Real.exp (2 * a x)) (Real.exp (2 * a (x + e μ))) (Real.exp (a x))
      (Real.exp (a (x + e μ))) (s x)⁻¹ (s (x - e μ))⁻¹
      ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖
      |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))|
      ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ‖euclideanField v (x + e μ + e ν)‖
      ‖euclideanField (covariantStep e U ν *ᵥ v) x‖
      ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ (hE2 x) (hE2 (x + e μ)) hsx
      (norm_nonneg _) (norm_nonneg _) (hdw x μ)
    have hk1 : 0 ≤ κ₀ ^ 2 + η * κ₀ / 2 := by positivity
    have hk2 : 0 ≤ η * κ₀ / 2 := by positivity
    have hk3 : 0 ≤ κ₀ / 2 := by positivity
    refine K.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left rA hk1)) (mul_le_mul_of_nonneg_left rB hk2))
      (mul_le_mul_of_nonneg_left rC hk3)) (mul_le_mul_of_nonneg_left rD hk3))
  have hd (f : ι → ℝ) : ∑ ν, ∑ _μ : ι, f ν = Fintype.card ι * ∑ ν, f ν := by
    rw [mul_sum]
    exact sum_congr rfl fun ν _ ↦ by rw [sum_const, card_univ, nsmul_eq_mul]
  have Sa : ∑ ν, ∑ μ, ∑ x, 1 / 4 * (Real.exp (2 * a x) *
      ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2) =
      1 / 4 * ∑ μ, ∑ ν, ∑ x, Real.exp (2 * a x) *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum]
  have Sb : ∑ ν, ∑ μ, ∑ x, (κ₀ ^ 2 + η * κ₀ / 2) * (θ ^ 2 * L ^ 8 *
      (Real.exp (2 * a (x + e μ + e ν)) * (s (x + e μ + e ν))⁻¹ ^ 4 *
        ‖euclideanField v (x + e μ + e ν)‖ ^ 2)) =
      (κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2 *
        ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField v x‖ ^ 2 := by
    have h (ν μ : ι) : ∑ x, (κ₀ ^ 2 + η * κ₀ / 2) * (θ ^ 2 * L ^ 8 *
        (Real.exp (2 * a (x + e μ + e ν)) * (s (x + e μ + e ν))⁻¹ ^ 4 *
          ‖euclideanField v (x + e μ + e ν)‖ ^ 2)) =
        ∑ x, (κ₀ ^ 2 + η * κ₀ / 2) * (θ ^ 2 * L ^ 8 *
          (Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField v x‖ ^ 2)) :=
      Fintype.sum_equiv (Equiv.addRight (e μ + e ν)) _ _ fun x ↦ by
        simp only [Equiv.coe_addRight, add_assoc]
    simp only [h, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  have Sc : ∑ ν, ∑ μ, ∑ x, η * κ₀ / 2 * (L ^ 2 * (Real.exp (2 * a (x + e μ)) *
      (s (x + e μ))⁻¹ ^ 2 * ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ^ 2)) =
      η * κ₀ / 2 * L ^ 2 * Fintype.card ι * ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 := by
    have h (ν μ : ι) : ∑ x, η * κ₀ / 2 * (L ^ 2 * (Real.exp (2 * a (x + e μ)) *
        (s (x + e μ))⁻¹ ^ 2 * ‖euclideanField (covariantStep e U ν *ᵥ v) (x + e μ)‖ ^ 2)) =
        η * κ₀ / 2 * L ^ 2 * ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 := by
      rw [mul_sum]
      exact Fintype.sum_equiv (Equiv.addRight (e μ)) _ _ fun x ↦ by
        simp only [Equiv.coe_addRight]
        ring
    simp only [h]
    rw [hd (fun ν ↦ η * κ₀ / 2 * L ^ 2 * ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
      ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2), ← mul_sum]
    ring
  have Sd : ∑ ν, ∑ _μ : ι, ∑ x, κ₀ / 2 * (L ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
      ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2)) =
      κ₀ / 2 * L ^ 2 * Fintype.card ι * ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 := by
    rw [hd (fun ν ↦ ∑ x, κ₀ / 2 * (L ^ 2 * (Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
      ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2)))]
    simp only [← mul_sum]
    ring
  have Se : ∑ ν, ∑ μ, ∑ x, κ₀ / 2 * (θ ^ 2 * L ^ 2 * (Real.exp (2 * a (x + e ν - e μ)) *
      (s (x + e ν - e μ))⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ ^ 2)) =
      κ₀ / 2 * θ ^ 2 * L ^ 2 * Fintype.card ι * ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
        ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 := by
    have h (ν μ : ι) : ∑ x, κ₀ / 2 * (θ ^ 2 * L ^ 2 * (Real.exp (2 * a (x + e ν - e μ)) *
        (s (x + e ν - e μ))⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U μ *ᵥ v) (x + e ν - e μ)‖ ^ 2)) =
        κ₀ / 2 * θ ^ 2 * L ^ 2 * ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
          ‖euclideanField (covariantStep e U μ *ᵥ v) x‖ ^ 2 := by
      rw [mul_sum]
      exact Fintype.sum_equiv (Equiv.addRight (e ν - e μ)) _ _ fun x ↦ by
        simp only [Equiv.coe_addRight, add_sub_assoc]
        ring
    simp only [h]
    rw [sum_comm, hd (fun μ ↦ κ₀ / 2 * θ ^ 2 * L ^ 2 * ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
      ‖euclideanField (covariantStep e U μ *ᵥ v) x‖ ^ 2), ← mul_sum]
    ring
  refine (sum_le_sum fun ν _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ hpt ν μ x).trans
    (le_of_eq ?_)
  simp only [sum_add_distrib]
  rw [Sa, Sb, Sc, Sd, Se]
  ring

/-- **The weighted `L²` bound of the second covariant differences at a background** (scale form of
`sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le`): if every square holonomy at `x` is within
`κ₀ s(x)⁻²` of `1`, the weight `w = e^{2a}` moves across a step by at most
`η s(x)⁻¹ e^{a(x)} e^{a(x + e μ)}` and by at most the factor `θ` in either direction, and
`s(x)⁻¹ ≤ L s(x + e μ)⁻¹`, then with `Q₂ = ∑ w ‖∇∇ v‖²`, `Q₀ = ∑ w ‖Δ_c v‖²`,
`Q₁ = ∑ w s⁻² ‖∇ v‖²`, `Q₋ = ∑ w s⁻⁴ ‖v‖²`:
`Q₂ ≤ 2 (1 + η d / 2) Q₀ + 2 (η / 2 + (η L)² d + (η κ₀ + κ₀ + κ₀ θ²) L² d / 2) Q₁ +
2 (κ₀² + η κ₀ / 2) θ² L⁸ d² Q₋` (the three groups `sum_sum_norm_mul_abs_exp_sub_mul_norm_le`,
`sum_sum_sum_curvature_exp_le`, `sum_sum_sum_norm_mul_abs_exp_sub_mul_norm_le`, two quarters of
`Q₂` absorbed). In the scale `s = ℓ` each of `Q₀`, `Q₁`, `Q₋` is of the order of `‖f‖²` for
`v = G f` (entries 1 and 2 of T. Bałaban, CMP 99 (1985), 389, (3.46), p. 398, in their printed
target scales), so this is the step from them to entry 4. -/
theorem sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {s a : X → ℝ} {η κ₀ θ L : ℝ} (hη : 0 ≤ η)
    (hκ₀ : 0 ≤ κ₀) (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hs : ∀ x, 0 < s x)
    (hsL : ∀ x μ, (s x)⁻¹ ≤ L * (s (x + e μ))⁻¹)
    (hE : ∀ x μ, Real.exp (2 * a x) ≤ θ * Real.exp (2 * a (x + e μ)) ∧
      Real.exp (2 * a (x + e μ)) ≤ θ * Real.exp (2 * a x))
    (hdw : ∀ x μ, |Real.exp (2 * a x) - Real.exp (2 * a (x + e μ))| ≤
      η * (s x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + e μ))))
    (hU : ∀ x μ ν, ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      κ₀ * (s x)⁻¹ ^ 2)
    (v : X × κ → ℂ) :
    ∑ μ, ∑ ν, ∑ x, Real.exp (2 * a x) *
        ‖euclideanField (covariantStep e U μ *ᵥ (covariantStep e U ν *ᵥ v)) x‖ ^ 2 ≤
      2 * (1 + η / 2 * Fintype.card ι) * ∑ x, Real.exp (2 * a x) *
          ‖euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) x‖ ^ 2 +
        2 * (η / 2 + (η * L) ^ 2 * Fintype.card ι +
            (η * κ₀ + κ₀ + κ₀ * θ ^ 2) * L ^ 2 * Fintype.card ι / 2) *
          ∑ ν, ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 2 *
            ‖euclideanField (covariantStep e U ν *ᵥ v) x‖ ^ 2 +
        2 * ((κ₀ ^ 2 + η * κ₀ / 2) * θ ^ 2 * L ^ 8 * Fintype.card ι ^ 2) *
          ∑ x, Real.exp (2 * a x) * (s x)⁻¹ ^ 4 * ‖euclideanField v x‖ ^ 2 := by
  have raw := sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le e U
    (c := fun x ↦ κ₀ * (s x)⁻¹ ^ 2) hU (w := fun x ↦ Real.exp (2 * a x))
    (fun x ↦ (Real.exp_pos _).le) v
  beta_reduce at raw
  have g2 := sum_sum_norm_mul_abs_exp_sub_mul_norm_le e U hη hdw v
    ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v)
  have g3 := sum_sum_sum_curvature_exp_le e U hη hκ₀ hθ hL hs hsL hE hdw v
  have g4 := sum_sum_sum_norm_mul_abs_exp_sub_mul_norm_le e U hη hsL hdw v
  linarith [raw, g2, g3, g4]

end WeightScale

section Torus

variable [Fintype ι] [DecidableEq κ]

/-- **A Lipschitz exponential weight across a step**: if `|a - b| ≤ δ ≤ 1/2`, then
`|e^{2a} - e^{2b}| ≤ 4 δ e^a e^b` (`e^{2a} - e^{2b} = e^a e^b ((e^{a-b} - 1) - (e^{b-a} - 1))` and
`|e^z - 1| ≤ 2 |z|` for `|z| ≤ 1`). -/
theorem abs_exp_two_mul_sub_exp_two_mul_le {a b δ : ℝ} (h : |a - b| ≤ δ) (hδ : δ ≤ 1 / 2) :
    |Real.exp (2 * a) - Real.exp (2 * b)| ≤ 4 * δ * (Real.exp a * Real.exp b) := by
  have e : Real.exp (2 * a) - Real.exp (2 * b) =
      Real.exp a * Real.exp b * ((Real.exp (a - b) - 1) - (Real.exp (b - a) - 1)) := by
    have h1 : Real.exp (2 * a) = Real.exp a * Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (2 * b) = Real.exp a * Real.exp b * Real.exp (b - a) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h1, h2]
    ring
  have hab : |a - b| ≤ 1 := h.trans (hδ.trans (by norm_num))
  have hba : |b - a| ≤ 1 := by rw [abs_sub_comm]; exact hab
  have h3 := Real.abs_exp_sub_one_le hab
  have h4 := Real.abs_exp_sub_one_le hba
  rw [abs_sub_comm b a] at h4
  have hEE := mul_pos (Real.exp_pos a) (Real.exp_pos b)
  rw [e, abs_mul, abs_of_pos hEE]
  calc Real.exp a * Real.exp b * |(Real.exp (a - b) - 1) - (Real.exp (b - a) - 1)|
      ≤ Real.exp a * Real.exp b * (2 * |a - b| + 2 * |a - b|) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h3 h4)) hEE.le
    _ ≤ Real.exp a * Real.exp b * (4 * δ) := mul_le_mul_of_nonneg_left (by linarith) hEE.le
    _ = 4 * δ * (Real.exp a * Real.exp b) := by ring

/-- **The weighted `L²` bound of the second covariant differences at a background in the plaquette
class**: on the torus `(ℤ/n)^ι` with a multiscale geometry whose layers rise by at most one per
step, a background with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` (the class of T. Bałaban, CMP 99 (1985), 389,
(3.35), read through the plaquettes) and a weight `w = e^{2a}` with `a` `t`-Lipschitz in the layer
distance, `0 ≤ t ≤ 1/2`: `sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le` at `s = ℓ`,
`η = 4 t`, `θ = e^{2t}` and the scale ratio `L` (`abs_exp_two_mul_sub_exp_two_mul_le`,
`weight_bounds_of_lipschitz`, `layerScale_le_mul`, `norm_squareHolonomy_sub_one_le_of_site`). -/
theorem sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_plaquette [LinearOrder ι]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) {a : (ι → ZMod n) → ℝ}
    (ha : ∀ x y, |a x - a y| ≤ t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y)
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ μ, ∑ ν, ∑ x, Real.exp (2 * a x) * ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ
        (covariantStep (Pi.single · 1) U ν *ᵥ v)) x‖ ^ 2 ≤
      2 * (1 + 4 * t / 2 * Fintype.card ι) * ∑ x, Real.exp (2 * a x) *
          ‖euclideanField ((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
            covariantStep (Pi.single · 1) U μ) *ᵥ v) x‖ ^ 2 +
        2 * (4 * t / 2 + (4 * t * L) ^ 2 * Fintype.card ι +
            (4 * t * κ₀ + κ₀ + κ₀ * Real.exp (2 * t) ^ 2) * (L : ℝ) ^ 2 * Fintype.card ι / 2) *
          ∑ ν, ∑ x, Real.exp (2 * a x) * (layerScale L k Ω x)⁻¹ ^ 2 *
            ‖euclideanField (covariantStep (Pi.single · 1) U ν *ᵥ v) x‖ ^ 2 +
        2 * ((κ₀ ^ 2 + 4 * t * κ₀ / 2) * Real.exp (2 * t) ^ 2 * (L : ℝ) ^ 8 *
            Fintype.card ι ^ 2) *
          ∑ x, Real.exp (2 * a x) * (layerScale L k Ω x)⁻¹ ^ 4 * ‖euclideanField v x‖ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  obtain ⟨hbond, -⟩ := weight_bounds_of_lipschitz hgeom ht ha
  have hstep (x : ι → ZMod n) (μ : ι) : |a x - a (x + Pi.single μ 1)| ≤ t :=
    (hbond x μ).1.trans (div_le_self ht (one_le_layerScale hL0 x))
  have hsL (x : ι → ZMod n) (μ : ι) :
      (layerScale L k Ω x)⁻¹ ≤ (L : ℝ) * (layerScale L k Ω (x + Pi.single μ 1))⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (layerScale_pos hL0 x)
      (layerScale_pos hL0 _), one_mul]
    exact layerScale_le_mul hL0 (hadj x μ)
  have hE (x : ι → ZMod n) (μ : ι) : Real.exp (2 * a x) ≤
      Real.exp (2 * t) * Real.exp (2 * a (x + Pi.single μ 1)) ∧
      Real.exp (2 * a (x + Pi.single μ 1)) ≤ Real.exp (2 * t) * Real.exp (2 * a x) := by
    have h := abs_le.1 (hstep x μ)
    rw [← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hdw (x : ι → ZMod n) (μ : ι) :
      |Real.exp (2 * a x) - Real.exp (2 * a (x + Pi.single μ 1))| ≤
        4 * t * (layerScale L k Ω x)⁻¹ * (Real.exp (a x) * Real.exp (a (x + Pi.single μ 1))) := by
    have h := abs_exp_two_mul_sub_exp_two_mul_le (hbond x μ).1
      ((div_le_self ht (one_le_layerScale hL0 x)).trans ht1)
    rw [div_eq_mul_inv] at h
    linarith
  have hU' (x : ι → ZMod n) (μ ν : ι) :
      ‖((squareHolonomy (Pi.single · 1) U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ * (layerScale L k Ω x)⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv]
    by_cases hμν : μ = ν
    · subst hμν
      have h1 : squareHolonomy (Pi.single · (1 : ZMod n)) U x μ μ = 1 := by
        simp [squareHolonomy]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hκ₀ (sq_nonneg _)
    · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ by rw [← hp]; exact hU p) hμν
  exact sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le (Pi.single · 1) U (by positivity)
    hκ₀ (Real.exp_pos _).le (Nat.cast_nonneg L) (fun x ↦ layerScale_pos hL0 x) hsL hE hdw hU' v

end Torus

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.euclideanField_transportShift_comm_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_transportShift_comm_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_transportShift_comm_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_transportShift_comm_apply_le

/-- info:
'LatticeGauge.Multiscale.sum_covariantStep_comm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_covariantStep_comm_eq

/-- info:
'LatticeGauge.Multiscale.sum_sum_norm_covariantStep_mulVec_sq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_norm_covariantStep_mulVec_sq_eq

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_le_sum_norm_euclideanField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_star_dotProduct_le_sum_norm_euclideanField

/-- info:
'LatticeGauge.Multiscale.abs_re_sum_covariantStep_comm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.abs_re_sum_covariantStep_comm_le

/-- info:
'LatticeGauge.Multiscale.abs_re_sum_covariantStep_comm_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.abs_re_sum_covariantStep_comm_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.sum_sum_star_covariantStep_mulVec_dotProduct_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_star_covariantStep_mulVec_dotProduct_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_diagonal_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_star_dotProduct_diagonal_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.euclideanField_diagonal_transportShift_comm_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_diagonal_transportShift_comm_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_conjTranspose_transportShift_diagonal_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_conjTranspose_transportShift_diagonal_comm

/-- info:
'LatticeGauge.Multiscale.sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_sum_mul_norm_covariantStep_mulVec_sq_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_sum_norm_mul_abs_exp_sub_mul_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_sum_norm_mul_abs_exp_sub_mul_norm_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_norm_mul_abs_exp_sub_mul_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_norm_mul_abs_exp_sub_mul_norm_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_sum_curvature_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_sum_curvature_exp_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le

/-- info:
'LatticeGauge.Multiscale.abs_exp_two_mul_sub_exp_two_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.abs_exp_two_mul_sub_exp_two_mul_le

/-- info:
'LatticeGauge.Multiscale.sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_exp_mul_norm_covariantStep_mulVec_sq_le_of_plaquette
