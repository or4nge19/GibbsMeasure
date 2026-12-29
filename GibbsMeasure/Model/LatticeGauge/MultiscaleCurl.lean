/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage

/-!
# The covariant curl of lattice `1`-forms and the curvature of the gradients

On a lattice `X` (an additive group with unit steps `e`) with a unitary gauge field `U` on `ℂ^κ`,
a `1`-form is a vector indexed by the links and colours. Its **covariant curl**
(`covariantCurlMatrix`) on the oriented plaquettes `(x, (μ, ν))` is `∇_μ A_ν - ∇_ν A_μ`
(`covariantCurlMatrix_mulVec`), `∇ = S - 1` the covariant differences of
`GibbsMeasure.Model.LatticeGauge.MultiscaleOneForm`; each plaquette appears with both orientations,
so at `U = 1` `½ ‖C A‖²` is the Hessian of the Wilson action of CMP 99 (1985), 389, (3.12), and
`½ Cᴴ C` its operator `Δ` in (3.26); at `U ≠ 1`, `Δ(U) = D*D + Δ′(U)` (CMP 99 (3.10)) and
`½ Cᴴ C` is only the term `D*D` (for `SU(2)`, one link `diag(e^{iθ}, e^{-iθ})`, `A = diag(1, -1)`:
`½ ‖C A‖² = 2 (d - 1)`, the Hessian `2 (d - 1) cos θ`).

**The curl of a gradient is a commutator**
(`covariantCurlMatrix_mulVec_covariantDiffMatrix_mulVec`): `C (D_U w) = [∇_μ, ∇_ν] w`, and the
commutator is the plaquette defect (`norm_euclideanField_commutator_covariantStep_le`):
`‖([∇_μ, ∇_ν] w)(x)‖ ≤ ‖U(∂p) - 1‖ ‖w(x + e μ + e ν)‖`, `p` the square at `x` spanned by `μ` then
`ν`. With small plaquettes at `S` (`IsSmallAt`, CMP 99 (3.35)) and `w` supported on `S`, this is
**the curvature bound of the gradients** (`sum_norm_euclideanField_commutator_le`):
`∑_{x, μ, ν} ‖([∇_μ, ∇_ν] w)(x)‖² ≤ d² ε₀² ∑_z ℓ(z)^{-4} ‖w(z)‖²`, the hypothesis `hCX` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed` for the gauge directions `X = D_U` restricted to `S`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The curl of the gradients -/

section Curl

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]

/-- **The covariant curl** of a `1`-form on the oriented plaquettes:
`(C A)((x, (μ, ν)), i) = (∇_μ A_ν - ∇_ν A_μ)(x, i)`, `A_ν(y, i) = A((y, ν), i)`, `∇ = S - 1` the
covariant differences (`covariantStep`). Each plaquette appears with both orientations, so
`½ ‖C A‖²` is the sum over the plaquettes of the squared covariant curls. -/
noncomputable def covariantCurlMatrix (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    Matrix ((X × (ι × ι)) × κ) ((X × ι) × κ) ℂ :=
  of fun r b ↦ (if b.1.2 = r.1.2.2 then covariantStep e U r.1.2.1 (r.1.1, r.2) (b.1.1, b.2)
    else 0) - (if b.1.2 = r.1.2.1 then covariantStep e U r.1.2.2 (r.1.1, r.2) (b.1.1, b.2) else 0)

omit [AddCommGroup X] [DecidableEq X] [DecidableEq κ] in
/-- Reading one component of a `1`-form through a matrix on the fields. -/
theorem sum_ite_component_mul (M : Matrix (X × κ) (X × κ) ℂ) (A : (X × ι) × κ → ℂ) (α : ι)
    (r : X × κ) :
    ∑ b : (X × ι) × κ, (if b.1.2 = α then M r (b.1.1, b.2) else 0) * A b =
      (M *ᵥ fun s ↦ A ((s.1, α), s.2)) r := by
  simp only [mulVec, dotProduct, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_ite_eq' univ α]
  simp

/-- The curl acts componentwise: `(C A)((x, (μ, ν)), i) = (∇_μ A_ν - ∇_ν A_μ)(x, i)`. -/
theorem covariantCurlMatrix_mulVec (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (A : (X × ι) × κ → ℂ) (x : X) (μ ν : ι) (i : κ) :
    (covariantCurlMatrix e U *ᵥ A) ((x, (μ, ν)), i) =
      (covariantStep e U μ *ᵥ fun r ↦ A ((r.1, ν), r.2)) (x, i) -
        (covariantStep e U ν *ᵥ fun r ↦ A ((r.1, μ), r.2)) (x, i) := by
  rw [← sum_ite_component_mul, ← sum_ite_component_mul, ← sum_sub_distrib]
  simp only [mulVec, dotProduct, covariantCurlMatrix, of_apply, sub_mul]

/-- **The curl of a gradient is the commutator**: `C (D_U w) = [∇_μ, ∇_ν] w`. -/
theorem covariantCurlMatrix_mulVec_covariantDiffMatrix_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : X × κ → ℂ) (x : X) (μ ν : ι) (i : κ) :
    (covariantCurlMatrix e U *ᵥ (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ w))
        ((x, (μ, ν)), i) =
      ((covariantStep e U μ * covariantStep e U ν - covariantStep e U ν * covariantStep e U μ) *ᵥ
        w) (x, i) := by
  have h : ∀ α, (fun r : X × κ ↦
      (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ w) ((r.1, α), r.2)) =
      covariantStep e U α *ᵥ w :=
    fun α ↦ funext fun r ↦ covariantDiffMatrix_mulVec_eq e U α w r.1 r.2
  rw [covariantCurlMatrix_mulVec, h, h,
    Matrix.sub_mulVec (covariantStep e U μ * covariantStep e U ν)
      (covariantStep e U ν * covariantStep e U μ) w, Pi.sub_apply, mulVec_mulVec, mulVec_mulVec]

omit [Fintype ι] [DecidableEq ι] in
/-- **The commutator of two covariant differences is a plaquette defect**:
`‖([∇_μ, ∇_ν] w)(x)‖ ≤ ‖U(∂p) - 1‖ ‖w(x + e μ + e ν)‖`, `p` the square at `x` spanned by `μ`
then `ν`. -/
theorem norm_euclideanField_commutator_covariantStep_le (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : X × κ → ℂ) (x : X) (μ ν : ι) :
    ‖euclideanField ((covariantStep e U μ * covariantStep e U ν -
        covariantStep e U ν * covariantStep e U μ) *ᵥ w) x‖ ≤
      ‖((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ *
        ‖euclideanField w (x + e μ + e ν)‖ := by
  have hc : covariantStep e U μ * covariantStep e U ν -
      covariantStep e U ν * covariantStep e U μ =
      transportShift e U μ * transportShift e U ν -
        transportShift e U ν * transportShift e U μ := by
    simp only [covariantStep, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hsub : ∀ v v' : X × κ → ℂ, euclideanField (v - v') x =
      euclideanField v x - euclideanField v' x := fun v v' ↦ by ext i; rfl
  set a : 𝔼 →L[ℂ] 𝔼 := (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
  set b : 𝔼 →L[ℂ] 𝔼 := (U ⟨x + e μ, ν⟩ : 𝔼 →L[ℂ] 𝔼)
  set c : 𝔼 →L[ℂ] 𝔼 := (U ⟨x + e ν, μ⟩ : 𝔼 →L[ℂ] 𝔼)
  set f : 𝔼 →L[ℂ] 𝔼 := (U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼)
  set v := euclideanField w (x + e μ + e ν)
  have hval : euclideanField ((covariantStep e U μ * covariantStep e U ν -
      covariantStep e U ν * covariantStep e U μ) *ᵥ w) x = a (b v) - f (c v) := by
    rw [hc, sub_mulVec, hsub, ← mulVec_mulVec, ← mulVec_mulVec,
      euclideanField_transportShift_mulVec, euclideanField_transportShift_mulVec,
      euclideanField_transportShift_mulVec, euclideanField_transportShift_mulVec,
      add_right_comm x (e ν) (e μ)]
  have hH : ((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) =
      a * b * star c * star f := by
    simp only [squareHolonomy, ← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star]
    rfl
  have hc' : star c * c = 1 := Unitary.star_mul_self_of_mem (U ⟨x + e ν, μ⟩).2
  have hf' : star f * f = 1 := Unitary.star_mul_self_of_mem (U ⟨x, ν⟩).2
  have hdiff : a (b v) - f (c v) =
      (((squareHolonomy e U x μ ν : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1) (f (c v)) := by
    have h1 : (a * b * star c * star f) (f (c v)) = a (b v) := by
      have : a * b * star c * star f * f * c = a * b := by
        rw [mul_assoc (a * b * star c), hf', mul_one, mul_assoc, hc', mul_one]
      calc (a * b * star c * star f) (f (c v)) = (a * b * star c * star f * f * c) v := rfl
        _ = a (b v) := by rw [this]; rfl
    rw [hH, _root_.sub_apply, one_apply_eq_self, h1]
  rw [hval, hdiff]
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  congr 1
  change ‖((U ⟨x, ν⟩ * U ⟨x + e ν, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) v‖ = ‖v‖
  exact Unitary.norm_map _ v

end Curl

section CurlTorus

variable [NeZero n]

/-- **The curvature bound on the gradients** (the hypothesis `hCX` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed`): with small plaquettes at `S` and `w` supported on `S`,
`∑_{x, μ, ν} ‖([∇_μ, ∇_ν] w)(x)‖² ≤ d² ε₀² ∑_z ℓ(z)^{-4} ‖w(z)‖²`. -/
theorem sum_norm_euclideanField_commutator_le {S : Finset (ι → ZMod n)} {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {ε₀ : ℝ} (hU : IsSmallAt S L k Ω U ε₀)
    {w : (ι → ZMod n) × κ → ℂ} (hw : ∀ x i, x ∉ S → w (x, i) = 0) :
    ∑ x, ∑ μ, ∑ ν, ‖euclideanField ((covariantStep (Pi.single · 1) U μ *
        covariantStep (Pi.single · 1) U ν - covariantStep (Pi.single · 1) U ν *
          covariantStep (Pi.single · 1) U μ) *ᵥ w) x‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * ε₀ ^ 2 *
        ∑ z, ‖euclideanField w z‖ ^ 2 / layerScale L k Ω z ^ 4 := by
  set G : (ι → ZMod n) → ℝ := fun z ↦ ε₀ ^ 2 * (‖euclideanField w z‖ ^ 2 /
    layerScale L k Ω z ^ 4) with hG
  have hpt : ∀ x μ ν, ‖euclideanField ((covariantStep (Pi.single · 1) U μ *
      covariantStep (Pi.single · 1) U ν - covariantStep (Pi.single · 1) U ν *
        covariantStep (Pi.single · 1) U μ) *ᵥ w) x‖ ^ 2 ≤
      G (x + (Pi.single μ 1 + Pi.single ν 1)) := by
    intro x μ ν
    set z := x + ((Pi.single μ 1 : ι → ZMod n) + Pi.single ν 1) with hz
    have hz' : x + Pi.single μ 1 + Pi.single ν 1 = z := add_assoc _ _ _
    have h1 := norm_euclideanField_commutator_covariantStep_le (Pi.single · 1) U w x μ ν
    rw [hz'] at h1
    by_cases hzS : z ∈ S
    · have h2 := hU x μ ν z (Or.inr (Or.inr (Or.inr hz'.symm))) hzS
      have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      calc _ ≤ (ε₀ / layerScale L k Ω z ^ 2 * ‖euclideanField w z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ = G z := by
            rw [hG]
            ring
    · have h0 : euclideanField w z = 0 := by
        ext i
        simp [euclideanField, hw z i hzS]
      rw [h0, norm_zero, mul_zero] at h1
      have h4 := le_antisymm h1 (norm_nonneg _)
      rw [h4, hG]
      simp only [h0, norm_zero]
      norm_num
  calc _ ≤ ∑ x, ∑ μ, ∑ ν, G (x + (Pi.single μ 1 + Pi.single ν 1)) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt x μ ν
    _ = ∑ μ : ι, ∑ ν : ι, ∑ z, G z := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun ν _ ↦ ?_
        exact Equiv.sum_comp (Equiv.addRight ((Pi.single μ 1 + Pi.single ν 1 : ι → ZMod n))) G
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, hG, ← mul_sum]
        ring

end CurlTorus

end LatticeGauge.Multiscale
