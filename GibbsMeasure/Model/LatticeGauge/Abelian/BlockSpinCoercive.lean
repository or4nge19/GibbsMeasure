/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockMeanPropagator

/-!
# The Gaussian block-spin step of fibre-valued site fields on the torus

On the torus `(ℤ/LN)^ι` (`d = #ι`) blocked to `(ℤ/N)^ι` with blocks of side `L`, a site field
with values in the fibre `𝕜^s` (`𝕜 = ℝ` or `ℂ`, `s` any finite type: every finite-dimensional
real or complex inner-product space in an orthonormal basis) is averaged by the block mean
`Q′ = torusSiteAverage L N` in every fibre coordinate, `Q′ ⊗ₖ 1`. No new average is defined.

* `toMatrix'_torusSiteAverage_mul_transpose`: in counting coordinates `Q′ Q′ᵀ = L^{-d}`, and
  `Q′ᵀ ψ = L^{-d} ψ ∘ torusBlockIndex` (`transpose_toMatrix'_torusSiteAverage_mulVec`); the right
  inverse of `Q′` is the unweighted lift `ψ ∘ torusBlockIndex`
  (`torusSiteAverage_comp_torusBlockIndex`); with scalars in `𝕜`,
  `map_toMatrix'_torusSiteAverage_mul_conjTranspose`.
* `inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_torusSiteAverage`: **the
  block-spin coercivity with `d`, `L` and the fibre as parameters** — for every fine operator `A`
  with `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, and every penalty `b > 0`, the coarse operator
  `Matrix.penaltySchur A (Q′ ⊗ₖ 1) b` satisfies `(b⁻¹ + L^{-d} μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D v⟩`.
* `penaltySchur_torusSiteAverage_smul_one`: at `A = μ` the coarse operator is exactly
  `(b⁻¹ + L^{-d} μ⁻¹)⁻¹`: the constant is attained; `penaltySchur_torusSiteAverage_fin_one_two`
  is the witness in `d = 1`, `L = 2`, with a two-dimensional fibre.

For the fine counting weight `w_f = L^{-d} w_c` relative to the coarse weight `w_c` (the metric
of the lattice of spacing `L^{-k}`, J. Dimock, Rev. Math. Phys. 25 (2013), 1330010, §2.1,
(15)–(17)), the weighted adjoint of `Q′` is `Q* = L^d Q′ᵀ`, so `Q′ Q* = 1`; this file proves the
counting-coordinate identities and bound, and a bound in the weighted pairings needs the fine
coercivity constant and the penalty in the same pairings.
-/

@[expose] public section

noncomputable section

open Finset Matrix RCLike
open scoped Kronecker

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The block mean is normalised**: `Q′ Q′ᵀ = L^{-d}`. -/
theorem toMatrix'_torusSiteAverage_mul_transpose :
    LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N) *
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N))ᵀ =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • (1 : Matrix (ι → ZMod N) (ι → ZMod N) ℝ) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ψ ↦ ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec,
    transpose_toMatrix'_torusSiteAverage_mulVec, smul_mulVec, one_mulVec]
  have h : (fun x ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * ψ (torusBlockIndex L N x)) =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • (ψ ∘ torusBlockIndex L N) := rfl
  rw [h, LinearMap.toMatrix'_mulVec, map_smul, torusSiteAverage_comp_torusBlockIndex]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The block mean with scalars in `𝕜` is normalised**: `Q′ Q′ᴴ = L^{-d}`. -/
theorem map_toMatrix'_torusSiteAverage_mul_conjTranspose :
    (LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N)).map (algebraMap ℝ 𝕜) *
        ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N)).map (algebraMap ℝ 𝕜))ᴴ =
      ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (ι → ZMod N) (ι → ZMod N) 𝕜) := by
  rw [← conjTranspose_map _ fun r ↦ algebraMap_star_comm r,
    conjTranspose_eq_transpose_of_trivial, ← Matrix.map_mul,
    toMatrix'_torusSiteAverage_mul_transpose]
  ext i j
  by_cases h : i = j <;> simp [h, RCLike.algebraMap_eq_ofReal]

/-- **The Gaussian block-spin coercivity of fibre-valued site fields** with the dimension
`d = #ι`, the blocking factor `L` and the fibre `𝕜^s` as parameters: for every fine operator
`A` on the fields `(ℤ/LN)^ι × s → 𝕜` with `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, and every penalty
`b > 0`, the coarse operator of the block mean `Q′ ⊗ₖ 1` satisfies
`(b⁻¹ + L^{-d} μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D v⟩` for every coarse field `v`. -/
theorem inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_torusSiteAverage
    {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix ((ι → ZMod (L * N)) × s) ((ι → ZMod (L * N)) × s) 𝕜} {b μ : ℝ} (hb : 0 < b)
    (hμ : 0 < μ) (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (v : (ι → ZMod N) × s → 𝕜) :
    (b⁻¹ + ((L : ℝ) ^ Fintype.card ι)⁻¹ * μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchur A
        ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N)).map (algebraMap ℝ 𝕜) ⊗ₖ
          (1 : Matrix s s 𝕜)) b *ᵥ v)) :=
  inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb hμ (by positivity) hA
    (re_star_dotProduct_kronecker_one_mulVec_le
      (re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq (by positivity)
        map_toMatrix'_torusSiteAverage_mul_conjTranspose)) v

/-- **The constant is attained**: at `A = μ` the coarse operator of the block mean `Q′ ⊗ₖ 1` is
`(b⁻¹ + L^{-d} μ⁻¹)⁻¹`, for every `d`, `L`, `N` and fibre. -/
theorem penaltySchur_torusSiteAverage_smul_one {s : Type*} [Fintype s] [DecidableEq s]
    {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    penaltySchur ((μ : 𝕜) • 1)
        ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N)).map (algebraMap ℝ 𝕜) ⊗ₖ
          (1 : Matrix s s 𝕜)) b =
      (((b⁻¹ + ((L : ℝ) ^ Fintype.card ι)⁻¹ * μ⁻¹)⁻¹ : ℝ) : 𝕜) • 1 :=
  penaltySchur_smul_one _ hb hμ (by positivity)
    (kronecker_one_mul_conjTranspose_kronecker_one
      map_toMatrix'_torusSiteAverage_mul_conjTranspose)

/-- **Witness** in `d = 1`, `L = 2`, `N = 1`, with the two-dimensional fibre `𝕜²`: the coarse
operator of `A = μ` is `(b⁻¹ + μ⁻¹ / 2)⁻¹`. -/
theorem penaltySchur_torusSiteAverage_fin_one_two {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ) :
    penaltySchur ((μ : 𝕜) • 1)
        ((LinearMap.toMatrix' (torusSiteAverage (ι := Fin 1) 2 1)).map (algebraMap ℝ 𝕜) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) 𝕜)) b = (((b⁻¹ + 2⁻¹ * μ⁻¹)⁻¹ : ℝ) : 𝕜) • 1 := by
  rw [penaltySchur_torusSiteAverage_smul_one hb hμ]
  norm_num

end LatticeGauge.Abelian

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_torusSiteAverage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Abelian.inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_torusSiteAverage

/-- info:
'LatticeGauge.Abelian.penaltySchur_torusSiteAverage_fin_one_two' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.penaltySchur_torusSiteAverage_fin_one_two

/-- info:
'LatticeGauge.Abelian.toMatrix'_torusSiteAverage_mul_transpose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.toMatrix'_torusSiteAverage_mul_transpose

/-- info:
'LatticeGauge.Abelian.map_toMatrix'_torusSiteAverage_mul_conjTranspose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.map_toMatrix'_torusSiteAverage_mul_conjTranspose

/-- info:
'LatticeGauge.Abelian.penaltySchur_torusSiteAverage_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.penaltySchur_torusSiteAverage_smul_one
