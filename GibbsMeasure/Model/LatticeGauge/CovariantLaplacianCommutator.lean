/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSecondDifference
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion

/-!
# The commutator of the covariant Laplacian with a covariant difference, pointwise

For a unitary gauge field `U` on a lattice `X` with unit steps `e`, the transported shifts
`(S_μ v)(x) = U(x, μ) v(x + e μ)`, the covariant differences `∇_μ = S_μ - 1` and the covariant
Laplacian `Δ_c = ∑_μ ∇_μᴴ ∇_μ`:

* `euclideanField_covariantLaplacian_mulVec`: `(Δ_c v)(z) = ∑_μ (2 v(z) - U(z - e μ, μ)⋆ v(z - e μ)
  - U(z, μ) v(z + e μ))`; `euclideanField_covariantStep_mulVec`:
  `(∇_μ w)(z) = U(z, μ) w(z + e μ) - w(z)`.
* `euclideanField_covariantLaplacian_comm_covariantStep_mulVec`: the commutator `[Δ_c, ∇_ν]` at a
  site, as differences of the two transports around the squares through the bond `(x, ν)` (the
  operator form is `sum_covariantStep_comm_eq`).
* `sub_add_sub_eq_squareHolonomy`: the terms of one direction `μ`, exactly, through the defects
  `P - 1` of the square at `x - e μ` and of the square at `x`;
  `norm_neg_star_mul_star_sub_one_mul_add_sub_one_sub_le`,
  `norm_neg_star_mul_star_sub_one_mul_add_sub_one_add_le`: the remainders against the two
  orientations of the plaquette divergence are `a⋆ (P - 1)⋆ (P - 1) a` and `(Q - 1)⋆ (Q - 1)`,
  quadratic in the defects; `norm_neg_apply_sub_sub_star_apply_sub_apply_le` splits the terms.
* `norm_euclideanField_covariantLaplacian_comm_sub_plaquetteDivergence_le`: at every site,
  `([Δ_c, ∇_ν] w)(x) = (D⋆ ∂U)(x, ν) (S_ν w)(x)` up to the sum over `μ` of
  `(m(x - e μ)² + m(x)²) ‖w(x + e ν)‖ + m(x) ‖∇_μ w(x + e ν)‖ + m(x - e μ) ‖∇_μ w(x - e μ + e ν)‖`,
  `m` the plaquette defects, `D⋆ ∂U = plaquetteDivergence` (T. Bałaban, CMP 99 (1985), 75,
  (1.1)-(1.2)) in the orientation of `plaquetteDivergence_apply`. Exact algebra, every unitary
  field, no smallness.
* `norm_euclideanField_covariantLaplacian_comm_le_of_plaquette`: hence, on the torus with the
  layer scale `ℓ`, for `‖U(∂p) - 1‖ ≤ α ℓ⁻²` and `‖D⋆ ∂U‖ ≤ α ℓ⁻³`:
  `‖([Δ_c, ∇_ν] w)(x)‖ ≤ (α ℓ⁻³ + 2 d α² L⁴ ℓ⁻⁴) |w| + α L² ℓ⁻² ∑_μ |∇_μ w|`, the fields read
  within distance `2` of `x`.

These are the sup (pointwise) forms; the `L²` forms of the same commutator terms, with weights,
are `sum_sum_norm_covariantStep_mulVec_sq_eq` and
`sum_sum_sum_exp_mul_norm_covariantStep_mulVec_sq_le` (`MultiscaleOneFormSecondDifference`).
The sup forms enter the Schauder step for the second covariant differences of the scalar Green
function (CMP 99 (1985), 389) for a Lipschitz source in `MultiscaleGreenSchauder`: in weighted
sup norms by `norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette`, and in the step
`norm_euclideanField_torusDiffMatrix_covariantStep_inv_mulVec_le_of_cells` with its class form
`exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_plaquette`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} {X : Type*} [AddCommGroup X] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

section Laplacian

variable [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The covariant Laplacian at a site**: `(Δ_c v)(z) = ∑_μ (2 v(z) - U(z - e μ, μ)⋆ v(z - e μ)
- U(z, μ) v(z + e μ))`, `Δ_c = ∑_μ ∇_μᴴ ∇_μ`, `∇_μ = S_μ - 1`: the form
`euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec` of `Dᴴ D`, read through
`conjTranspose_covariantDiffMatrix_mul_self` (`Dᴴ D = ∑_μ ∇_μᴴ ∇_μ`). -/
theorem euclideanField_covariantLaplacian_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) (z : X) :
    euclideanField ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ v) z =
      ∑ μ, ((2 : ℂ) • euclideanField v z -
        star (U ⟨z - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (z - e μ)) -
        (U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (z + e μ))) := by
  rw [← conjTranspose_covariantDiffMatrix_mul_self,
    euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [two_smul]
  abel

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclideanField_covariantLaplacian_mulVec

omit [Fintype ι] in
/-- **The covariant difference at a site**: `(∇_μ w)(z) = U(z, μ) w(z + e μ) - w(z)`. -/
theorem euclideanField_covariantStep_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (μ : ι) (w : X × κ → ℂ) (z : X) :
    euclideanField (covariantStep e U μ *ᵥ w) z =
      (U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (z + e μ)) - euclideanField w z := by
  change euclideanField ((transportShift e U μ - 1) *ᵥ w) z = _
  rw [sub_mulVec, one_mulVec, ← euclideanField_transportShift_mulVec]
  ext j
  rfl

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantStep_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclideanField_covariantStep_mulVec

/-- **The commutator `[Δ_c, ∇_ν]` at a site**, in transports. Said first: T. Bałaban, CMP 99 (1985),
389, Sect. C, uses the commutators `[D*D, h]` and `[Δ′, h]` with a function `h`; the commutator
with a covariant difference is not stated there:
`([Δ_c, ∇_ν] w)(x) = ∑_μ (U(x, ν) U(x + e ν - e μ, μ)⋆ w(x + e ν - e μ)
- U(x - e μ, μ)⋆ U(x - e μ, ν) w(x - e μ + e ν) + U(x, ν) U(x + e ν, μ) w(x + e ν + e μ)
- U(x, μ) U(x + e μ, ν) w(x + e μ + e ν))`: the terms `2 w` of `Δ_c` cancel, and each bracket is a
difference of the two transports around a square, so it vanishes at a flat field. -/
theorem euclideanField_covariantLaplacian_comm_covariantStep_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι) (w : X × κ → ℂ) (x : X) :
    euclideanField (((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) * covariantStep e U ν -
        covariantStep e U ν * ∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ w) x =
      ∑ μ, ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (star (U ⟨x + e ν - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x + e ν - e μ))) -
        star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x - e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x - e μ + e ν))) +
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x + e ν + e μ))) -
        (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w (x + e μ + e ν))))) := by
  generalize hD : (∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) = D
  have hc : D * covariantStep e U ν - covariantStep e U ν * D =
      D * transportShift e U ν - transportShift e U ν * D := by
    simp only [covariantStep]
    noncomm_ring
  have hfield : ∀ a b : X × κ → ℂ, euclideanField (a - b) x =
      euclideanField a x - euclideanField b x := fun a b ↦ by
    ext j
    rfl
  rw [hc, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hfield, ← hD,
    euclideanField_transportShift_mulVec e U ν
      ((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ w) x,
    euclideanField_covariantLaplacian_mulVec, euclideanField_covariantLaplacian_mulVec, map_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [euclideanField_transportShift_mulVec, map_sub, map_smul]
  abel

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_comm_covariantStep_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms euclideanField_covariantLaplacian_comm_covariantStep_mulVec

end Laplacian

section Square

/-- **One direction of the commutator in plaquette defects** (abstract unitaries; around the square
at `y = x - e μ` the transports are `a = U(y, μ)`, `f = U(x, ν)`, `k = U(y + e ν, μ)`,
`h = U(y, ν)`, around the square at `x` they are `b = U(x, μ)`, `c = U(x + e μ, ν)`,
`d = U(x + e ν, μ)`, `f`): with the holonomies `P_y = a f k⁻¹ h⁻¹`, `P_x = b c d⁻¹ f⁻¹` and the
covariant differences `g₁ = k w₀ - v₁`, `g₂ = d v₂ - w₀`,
`f k⋆ v₁ - a⋆ h v₁ + (f d v₂ - b c v₂) = -(a⋆ (P_y⋆ - 1) a + (P_x - 1)) (f w₀) - (P_x - 1) (f g₂)
- a⋆ (P_y - 1) (h g₁)`. -/
theorem sub_add_sub_eq_squareHolonomy (a h k b c d f : unitary (𝔼 →L[ℂ] 𝔼)) (w₀ v₁ v₂ : 𝔼) :
    (f : 𝔼 →L[ℂ] 𝔼) (star (k : 𝔼 →L[ℂ] 𝔼) v₁) - star (a : 𝔼 →L[ℂ] 𝔼) ((h : 𝔼 →L[ℂ] 𝔼) v₁) +
        ((f : 𝔼 →L[ℂ] 𝔼) ((d : 𝔼 →L[ℂ] 𝔼) v₂) - (b : 𝔼 →L[ℂ] 𝔼) ((c : 𝔼 →L[ℂ] 𝔼) v₂)) =
      -((star (a : 𝔼 →L[ℂ] 𝔼) *
            (star ((a * f * k⁻¹ * h⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1) *
            (a : 𝔼 →L[ℂ] 𝔼) +
          (((b * c * d⁻¹ * f⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1)) ((f : 𝔼 →L[ℂ] 𝔼) w₀)) -
        (((b * c * d⁻¹ * f⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1)
          ((f : 𝔼 →L[ℂ] 𝔼) ((d : 𝔼 →L[ℂ] 𝔼) v₂ - w₀)) -
        star (a : 𝔼 →L[ℂ] 𝔼) ((((a * f * k⁻¹ * h⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1)
          ((h : 𝔼 →L[ℂ] 𝔼) ((k : 𝔼 →L[ℂ] 𝔼) w₀ - v₁))) := by
  have hc : ∀ (u : unitary (𝔼 →L[ℂ] 𝔼)) (y : 𝔼), star (u : 𝔼 →L[ℂ] 𝔼) ((u : 𝔼 →L[ℂ] 𝔼) y) = y :=
    fun u y ↦ congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T y) (Unitary.star_mul_self_of_mem u.2)
  simp only [← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    _root_.add_apply, one_apply_eq_self, map_sub, hc]
  abel

/-- info:
'LatticeGauge.Multiscale.sub_add_sub_eq_squareHolonomy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sub_add_sub_eq_squareHolonomy

/-- **The defect of a square against its conjugated holonomy, quadratic**: for unitaries `a, p, q`
of a C⋆-algebra, `-(a⋆ (p⋆ - 1) a + (q - 1)) - (a⋆ p a - q) = a⋆ (p - 1)⋆ (p - 1) a`, of norm at
most `‖p - 1‖²` (the orientation `μ < ν` of `plaquetteDivergence_apply`). -/
theorem norm_neg_star_mul_star_sub_one_mul_add_sub_one_sub_le {A : Type*} [CStarAlgebra A]
    (a p q : unitary A) :
    ‖-(star (a : A) * (star (p : A) - 1) * a + ((q : A) - 1)) - (star (a : A) * p * a - q)‖ ≤
      ‖(p : A) - 1‖ ^ 2 := by
  have hp : star (p : A) * p = 1 := Unitary.star_mul_self_of_mem p.2
  have ha : star (a : A) * a = 1 := Unitary.star_mul_self_of_mem a.2
  have key : -(star (a : A) * (star (p : A) - 1) * a + ((q : A) - 1)) -
      (star (a : A) * p * a - q) = ((star a : unitary A) : A) * (star ((p : A) - 1) *
        ((p : A) - 1)) * (a : A) := by
    rw [Unitary.coe_star]
    calc -(star (a : A) * (star (p : A) - 1) * a + ((q : A) - 1)) - (star (a : A) * p * a - q)
        = star (a : A) * (star ((p : A) - 1) * ((p : A) - 1)) * a +
            (1 - star (a : A) * (star (p : A) * p) * a) := by
          rw [star_sub, star_one]
          noncomm_ring
      _ = star (a : A) * (star ((p : A) - 1) * ((p : A) - 1)) * a := by
          rw [hp, mul_one, ha, sub_self, add_zero]
  rw [key, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    CStarRing.norm_star_mul_self, sq]

/-- info:
'LatticeGauge.Multiscale.norm_neg_star_mul_star_sub_one_mul_add_sub_one_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_neg_star_mul_star_sub_one_mul_add_sub_one_sub_le

/-- **The defect of a square against the reversed holonomy, quadratic**: for unitaries `a, p, q`
of a C⋆-algebra, `-(a⋆ (p⋆ - 1) a + (q - 1)) + (a⋆ p⋆ a - q⋆) = (q - 1)⋆ (q - 1)`, of norm at
most `‖q - 1‖²` (the orientation `ν < μ` of `plaquetteDivergence_apply`, where the square is read
in the order `ν, μ`, `squareHolonomy_swap`). -/
theorem norm_neg_star_mul_star_sub_one_mul_add_sub_one_add_le {A : Type*} [CStarAlgebra A]
    (a p q : unitary A) :
    ‖-(star (a : A) * (star (p : A) - 1) * a + ((q : A) - 1)) +
        (star (a : A) * star (p : A) * a - star (q : A))‖ ≤ ‖(q : A) - 1‖ ^ 2 := by
  have hq : star (q : A) * q = 1 := Unitary.star_mul_self_of_mem q.2
  have ha : star (a : A) * a = 1 := Unitary.star_mul_self_of_mem a.2
  have key : -(star (a : A) * (star (p : A) - 1) * a + ((q : A) - 1)) +
      (star (a : A) * star (p : A) * a - star (q : A)) = star ((q : A) - 1) * ((q : A) - 1) := by
    calc -(star (a : A) * (star (p : A) - 1) * a + ((q : A) - 1)) +
          (star (a : A) * star (p : A) * a - star (q : A))
        = star ((q : A) - 1) * ((q : A) - 1) + (star (a : A) * a - 1) +
            (1 - star (q : A) * q) := by
          rw [star_sub, star_one]
          noncomm_ring
      _ = star ((q : A) - 1) * ((q : A) - 1) := by
          simp only [ha, hq, sub_self, add_zero]
  rw [key, CStarRing.norm_star_mul_self, sq]

/-- info:
'LatticeGauge.Multiscale.norm_neg_star_mul_star_sub_one_mul_add_sub_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_neg_star_mul_star_sub_one_mul_add_sub_one_add_le

/-- **Splitting the commutator terms of one direction**: for operators `X, T, M, M'` and unitaries
`a, f, h`, `‖-X (f w₀) - M (f g₂) - a⋆ M' (h g₁) - T (f w₀)‖ ≤
‖-X - T‖ ‖w₀‖ + ‖M‖ ‖g₂‖ + ‖M'‖ ‖g₁‖` (the unitaries are isometries). -/
theorem norm_neg_apply_sub_sub_star_apply_sub_apply_le (X T M M' : 𝔼 →L[ℂ] 𝔼)
    (a f h : unitary (𝔼 →L[ℂ] 𝔼)) (w₀ g₁ g₂ : 𝔼) :
    ‖-(X ((f : 𝔼 →L[ℂ] 𝔼) w₀)) - M ((f : 𝔼 →L[ℂ] 𝔼) g₂) -
        star (a : 𝔼 →L[ℂ] 𝔼) (M' ((h : 𝔼 →L[ℂ] 𝔼) g₁)) - T ((f : 𝔼 →L[ℂ] 𝔼) w₀)‖ ≤
      ‖-X - T‖ * ‖w₀‖ + ‖M‖ * ‖g₂‖ + ‖M'‖ * ‖g₁‖ := by
  have e : -(X ((f : 𝔼 →L[ℂ] 𝔼) w₀)) - M ((f : 𝔼 →L[ℂ] 𝔼) g₂) -
      star (a : 𝔼 →L[ℂ] 𝔼) (M' ((h : 𝔼 →L[ℂ] 𝔼) g₁)) - T ((f : 𝔼 →L[ℂ] 𝔼) w₀) =
      (-X - T) ((f : 𝔼 →L[ℂ] 𝔼) w₀) - M ((f : 𝔼 →L[ℂ] 𝔼) g₂) -
        star (a : 𝔼 →L[ℂ] 𝔼) (M' ((h : 𝔼 →L[ℂ] 𝔼) g₁)) := by
    rw [_root_.sub_apply, _root_.neg_apply]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · calc ‖(-X - T) ((f : 𝔼 →L[ℂ] 𝔼) w₀)‖ ≤ ‖-X - T‖ * ‖(f : 𝔼 →L[ℂ] 𝔼) w₀‖ :=
          (-X - T).le_opNorm _
      _ = ‖-X - T‖ * ‖w₀‖ := by rw [Unitary.norm_map]
  · calc ‖M ((f : 𝔼 →L[ℂ] 𝔼) g₂)‖ ≤ ‖M‖ * ‖(f : 𝔼 →L[ℂ] 𝔼) g₂‖ := M.le_opNorm _
      _ = ‖M‖ * ‖g₂‖ := by rw [Unitary.norm_map]
  · calc ‖star (a : 𝔼 →L[ℂ] 𝔼) (M' ((h : 𝔼 →L[ℂ] 𝔼) g₁))‖ = ‖M' ((h : 𝔼 →L[ℂ] 𝔼) g₁)‖ := by
          rw [← Unitary.coe_star, Unitary.norm_map]
      _ ≤ ‖M'‖ * ‖(h : 𝔼 →L[ℂ] 𝔼) g₁‖ := M'.le_opNorm _
      _ = ‖M'‖ * ‖g₁‖ := by rw [Unitary.norm_map]

/-- info:
'LatticeGauge.Multiscale.norm_neg_apply_sub_sub_star_apply_sub_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_neg_apply_sub_sub_star_apply_sub_apply_le

end Square

section Divergence

variable [Fintype ι] [LinearOrder ι] [Fintype X] [DecidableEq X] [DecidableEq κ]

/-- **The commutator `[Δ_c, ∇_ν]` is the plaquette divergence up to quadratic and gradient
terms** (`D⋆ ∂U` of T. Bałaban, CMP 99 (1985), 75, (1.1)-(1.2), in the orientation of
`plaquetteDivergence_apply`; said first: CMP 99 (1985), 389, Sect. C, has the commutators
`[D*D, h]` and `[Δ′, h]` with a function `h`, not this one): at every site `x`,
`‖([Δ_c, ∇_ν] w)(x) - (D⋆ ∂U)(x, ν) (S_ν w)(x)‖ ≤ ∑_μ ((m_μ(x - e μ)² + m_μ(x)²) ‖w(x + e ν)‖
+ m_μ(x) ‖(∇_μ w)(x + e ν)‖ + m_μ(x - e μ) ‖(∇_μ w)(x - e μ + e ν)‖)`,
`m_μ(y) = ‖U(∂p) - 1‖` for the square at `y` spanned by `μ` then `ν`. Exact algebra with no
smallness: the first-order part of the commutator is the plaquette divergence applied to the
transported field; everything else carries two plaquette defects or one defect next to a covariant
difference. -/
theorem norm_euclideanField_covariantLaplacian_comm_sub_plaquetteDivergence_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι) (w : X × κ → ℂ) (x : X) :
    ‖euclideanField (((∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) * covariantStep e U ν -
        covariantStep e U ν * ∑ μ, (covariantStep e U μ)ᴴ * covariantStep e U μ) *ᵥ w) x -
      plaquetteDivergence e 1 U ⟨x, ν⟩ ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (x + e ν)))‖ ≤
    ∑ μ, ((‖((squareHolonomy e U (x - e μ) μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ^ 2 +
          ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ^ 2) *
          ‖euclideanField w (x + e ν)‖ +
        ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ *
          ‖euclideanField (covariantStep e U μ *ᵥ w) (x + e ν)‖ +
        ‖((squareHolonomy e U (x - e μ) μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ *
          ‖euclideanField (covariantStep e U μ *ᵥ w) (x - e μ + e ν)‖) := by
  rw [euclideanField_covariantLaplacian_comm_covariantStep_mulVec, plaquetteDivergence_apply,
    inv_one, one_smul, _root_.sum_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun μ _ ↦ ?_)
  dsimp only
  have p0 : x - e μ + e μ = x := sub_add_cancel _ _
  have p1 : x + e ν - e μ = x - e μ + e ν := by abel
  have p3 : x - e μ + e ν + e μ = x + e ν := by abel
  have p4 : x + e ν + e μ = x + e μ + e ν := add_right_comm _ _ _
  have hy : squareHolonomy e U (x - e μ) μ ν = U ⟨x - e μ, μ⟩ * U ⟨x, ν⟩ *
      (U ⟨x - e μ + e ν, μ⟩)⁻¹ * (U ⟨x - e μ, ν⟩)⁻¹ := by
    rw [squareHolonomy, p0]
  have hx : squareHolonomy e U x μ ν = U ⟨x, μ⟩ * U ⟨x + e μ, ν⟩ *
      (U ⟨x + e ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹ := rfl
  rw [p1, p4, sub_add_sub_eq_squareHolonomy (U ⟨x - e μ, μ⟩) (U ⟨x - e μ, ν⟩)
    (U ⟨x - e μ + e ν, μ⟩) (U ⟨x, μ⟩) (U ⟨x + e μ, ν⟩) (U ⟨x + e ν, μ⟩) (U ⟨x, ν⟩)
    (euclideanField w (x + e ν)) (euclideanField w (x - e μ + e ν))
    (euclideanField w (x + e μ + e ν)), ← hy, ← hx, euclideanField_covariantStep_mulVec,
    euclideanField_covariantStep_mulVec, p3, p4]
  refine (norm_neg_apply_sub_sub_star_apply_sub_apply_le _ _ _ _ _ _ _ _ _ _).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) le_rfl) le_rfl)
  have hpos : 0 ≤
      ‖((squareHolonomy e U (x - e μ) μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ^ 2 :=
    sq_nonneg _
  have hpos' : 0 ≤ ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ^ 2 :=
    sq_nonneg _
  split_ifs with h1 h2
  · simp only [← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star]
    exact (norm_neg_star_mul_star_sub_one_mul_add_sub_one_sub_le _ _ _).trans
      (le_add_of_nonneg_right hpos')
  · rw [squareHolonomy_swap e U (x - e μ) μ ν, squareHolonomy_swap e U x μ ν]
    simp only [← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star, sub_neg_eq_add]
    exact (norm_neg_star_mul_star_sub_one_mul_add_sub_one_add_le _ _ _).trans
      (le_add_of_nonneg_left hpos)
  · obtain rfl : μ = ν := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    simp [squareHolonomy]

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_comm_sub_plaquetteDivergence_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_euclideanField_covariantLaplacian_comm_sub_plaquetteDivergence_le

end Divergence

section Torus

variable [Fintype ι] [LinearOrder ι] [DecidableEq κ]

/-- **The commutator `[Δ_c, ∇_ν]` at a background with small plaquettes and small plaquette
divergence**, on the torus `(ℤ/n)^ι` with nested domains separated by `ϱ ≥ 1`, scale
`ℓ(x) = L^{j(x)}`: if `‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²` for every plaquette and
`‖(D⋆ ∂U)(l)‖ ≤ α ℓ(l)⁻³` for every link (the two scale conditions on the field), then at every
site
`‖([Δ_c, ∇_ν] w)(x)‖ ≤ α ℓ(x)⁻³ ‖w(x + e ν)‖ + ∑_μ (2 (α L² ℓ(x)⁻²)² ‖w(x + e ν)‖
+ α L² ℓ(x)⁻² (‖(∇_μ w)(x + e ν)‖ + ‖(∇_μ w)(x - e μ + e ν)‖))`, i.e. at most
`(α ℓ⁻³ + 2 d α² L⁴ ℓ⁻⁴) |w| + α L² ℓ⁻² ∑ |∇ w|` with every field read at distance `≤ 2` from `x`.
Constants: `2`, `d = #ι` and the powers `L²`, `L⁴` (the scale may drop by one layer from `x` to
`x - e μ`); they hold for every `n`, `k`, `Ω`, `ϱ ≥ 1`, field `U`, `α ≥ 0` and `w`. -/
theorem norm_euclideanField_covariantLaplacian_comm_le_of_plaquette {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 ≤ ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2)
    (hdiv : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ α / layerScale L k Ω l.site ^ 3)
    (ν : ι) (w : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
    ‖euclideanField (((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
          covariantStep (Pi.single · 1) U μ) * covariantStep (Pi.single · 1) U ν -
        covariantStep (Pi.single · 1) U ν * ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
          covariantStep (Pi.single · 1) U μ) *ᵥ w) x‖ ≤
      α / layerScale L k Ω x ^ 3 * ‖euclideanField w (x + Pi.single ν 1)‖ +
        ∑ μ, (2 * (α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) ^ 2 *
            ‖euclideanField w (x + Pi.single ν 1)‖ +
          α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 *
            (‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w) (x + Pi.single ν 1)‖ +
              ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w)
                (x - Pi.single μ 1 + Pi.single ν 1)‖)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hℓ : ∀ z, 0 < layerScale L k Ω z := fun z ↦ layerScale_pos (by omega) z
  have hm : ∀ (z : ι → ZMod n) (μ : ι),
      ‖((squareHolonomy (Pi.single · 1) U z μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        α / layerScale L k Ω z ^ 2 := by
    intro z μ
    by_cases h : μ = ν
    · subst h
      have h0 : 0 ≤ α / layerScale L k Ω z ^ 2 := div_nonneg hα (sq_nonneg _)
      simpa [squareHolonomy] using h0
    · exact norm_squareHolonomy_sub_one_le_of_site (fun p hp ↦ hp ▸ hU p) h
  have hc : 0 ≤ α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 := by
    have := hℓ x
    positivity
  have hmx : ∀ μ : ι,
      ‖((squareHolonomy (Pi.single · 1) U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 := by
    intro μ
    refine (hm x μ).trans ?_
    rw [mul_comm α, mul_div_assoc]
    exact le_mul_of_one_le_left (div_nonneg hα (sq_nonneg _)) (one_le_pow₀ hL)
  have hmy : ∀ μ : ι, ‖((squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν :
      unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 := by
    intro μ
    refine (hm _ μ).trans ?_
    have hd : torusDist (x - Pi.single μ 1) x ≤
        ϱ * (L : ℝ) ^ (layer k Ω (x - Pi.single μ 1) + 1) := by
      have h1 := torusDist_add_single_le (x - Pi.single μ 1) μ
      rw [sub_add_cancel] at h1
      exact h1.trans (one_le_mul_of_one_le_of_one_le hϱ (one_le_pow₀ hL))
    have hlay := layerScale_le_mul (k := k) (Ω := Ω) hL1
      (layer_le_add_one_of_torusDist_le hgeom.nested hsep hd)
    have hy := hℓ (x - Pi.single μ 1)
    have hx := hℓ x
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : layerScale L k Ω x ^ 2 ≤ ((L : ℝ) * layerScale L k Ω (x - Pi.single μ 1)) ^ 2 :=
      pow_le_pow_left₀ hx.le hlay 2
    calc α * layerScale L k Ω x ^ 2
        ≤ α * ((L : ℝ) * layerScale L k Ω (x - Pi.single μ 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hα
      _ = α * (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) ^ 2 := by ring
  refine (norm_le_insert' _ (plaquetteDivergence (Pi.single · 1) 1 U ⟨x, ν⟩
    ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField w (x + Pi.single ν 1))))).trans
    (add_le_add ?_ ((norm_euclideanField_covariantLaplacian_comm_sub_plaquetteDivergence_le
      _ U ν w x).trans (sum_le_sum fun μ _ ↦ ?_)))
  · refine ((plaquetteDivergence (Pi.single · 1) 1 U ⟨x, ν⟩).le_opNorm _).trans ?_
    rw [Unitary.norm_map]
    exact mul_le_mul_of_nonneg_right (hdiv ⟨x, ν⟩) (norm_nonneg _)
  · have h2 : ‖((squareHolonomy (Pi.single · 1) U (x - Pi.single μ 1) μ ν :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ^ 2 +
        ‖((squareHolonomy (Pi.single · 1) U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ^ 2 ≤
          2 * (α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) ^ 2 := by
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (hmy μ) 2
      have a2 := pow_le_pow_left₀ (norm_nonneg _) (hmx μ) 2
      linarith
    calc _ ≤ 2 * (α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) ^ 2 *
            ‖euclideanField w (x + Pi.single ν 1)‖ +
          α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 *
            ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w) (x + Pi.single ν 1)‖ +
          α * (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 *
            ‖euclideanField (covariantStep (Pi.single · 1) U μ *ᵥ w)
              (x - Pi.single μ 1 + Pi.single ν 1)‖ := by
          gcongr
          · exact hmx μ
          · exact hmy μ
      _ = _ := by ring

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_comm_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_euclideanField_covariantLaplacian_comm_le_of_plaquette

end Torus

end LatticeGauge.Multiscale
