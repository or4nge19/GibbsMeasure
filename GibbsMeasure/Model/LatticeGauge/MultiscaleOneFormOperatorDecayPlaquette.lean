/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormLowerBoundBackground

/-!
# The inverse of the `1`-form operator at the backgrounds with small plaquettes

**Against the print's setting, first.** The print's operator (T. Bałaban, CMP 99 (1985), 389,
(3.122), p. 420, `G⁻¹ = Δ_π + D R D* + Q* a Q`) is on a domain `Ω₀` with Dirichlet conditions on
`Ω₀ᶜ` (p. 417); here the domain is the torus. The averages are the covariant model
(`layerCellSumMatrix`, `levelLineSumMatrix` at `U`), ANOTHER OBJECT than the print's (3.15),
(3.19). The part `E` (the print's `Δ'(U) - Δ'_π(U)` of (3.10), (3.120)) stays a binder, and the
block Schur bound `𝒩_ν(S E S) ≤ e₀` of it stays a PREMISE; at `E = 0` the part is absent.

* `exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette_le`:
  the operator with the part `E` is invertible with the block decay at every background with
  `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, the constants chosen before the volume, the depth, the domains, the
  background and `E`.
* `exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette_le`:
  the block Schur bound of its scaled inverse at a rate `ν'`, uniformly at those backgrounds.

Both are the reductions of `MultiscaleOneFormOperatorDecay` with their premise, the lower bound of
the operator at the covariant model, given by
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, Sect. D, pp. 417–423.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable (ι κ) in
/-- **Statement 4 on the operator of record at the backgrounds with small plaquettes** (AGAINST
THE PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`,
T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the averages are the covariant model
`layerCellSumMatrix`, `levelLineSumMatrix` at `U`, ANOTHER OBJECT than the print's (3.15),
(3.19); the part `E`, the print's `Δ'(U) - Δ'_π(U)` of (3.10), (3.120), is a binder and its
block Schur bound `𝒩_ν(S E S) ≤ e₀` STAYS A PREMISE; the volume hypothesis `4 L^k ≤ n`; NO
PRINTED COUNTERPART: toward Theorem 3.12, p. 423, (3.133), p. 422): for `L ≥ 2` and `a > 0`
there are `K₃ > 0`, `κ₀ > 0` and the constants `c_g, c_K, λ, λ_K, ϱ₀`, chosen from `d`, `κ`, `L`
and `a` only, before `ν, ϱ`, `e₀, t`, the volume, the depth, the domains, the field and `E`; for
every `e₀ ≤ K₃⁻¹` and `t` within the budget, at every field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and
every `E` with `𝒩_ν(S E S) ≤ e₀`, the operator `G⁻¹ + E` is invertible and the blocks of
`S⁻¹ (G⁻¹ + E)⁻¹ S⁻¹` between the cells of the corners `y`, `z` are at most
`2 K₃ e^{2 d t} e^{-t D(y, z)}`. The premise of
`exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette`,
the lower bound at the covariant model, is
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette`. -/
theorem
    exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette_le
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ κ₀ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧
      0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
      IsUnit (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod n, layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
              (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y z)) :=
  exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette ι κ hL
    ha (exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ hL ha)

variable (ι κ) in
/-- **The hand-off to statement 5 at the backgrounds with small plaquettes, uniformly** (AGAINST
THE PRINT, FIRST: the print's operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`,
T. Bałaban, CMP 99 (1985), 389, p. 417, here the torus; the averages are the covariant model
`layerCellSumMatrix`, `levelLineSumMatrix` at `U`, ANOTHER OBJECT than the print's (3.15),
(3.19); the part `E` is a binder and its block Schur bound `𝒩_ν(S E S) ≤ e₀` STAYS A PREMISE; the
volume hypothesis `4 L^k ≤ n`; NO PRINTED COUNTERPART: the bound of the inverse used for (3.132),
p. 422): with the constants `K₃, κ₀, c_g, c_K, λ, λ_K, ϱ₀` of
`exists_isUnit_and_blockNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette_le`,
chosen before `ν, ϱ`, `e₀, t, ν'`, the volume, the depth, the domains, the field and `E`, for
every rate `ν' > 0` with `2 ν' ≤ t` and the counting condition at `ν'`, the operator `G⁻¹ + E`
at every field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and every `E` with `𝒩_ν(S E S) ≤ e₀` is invertible
and the block Schur norm at the rate `ν'` of `diag((ℓ : ℂ)⁻¹) (G⁻¹ + E)⁻¹ diag((ℓ : ℂ)⁻¹)` is at
most `a₀ = 2 K₃ e^{2 d t} κ_{ν'}`, a number of `K₃`, `d`, `t`, `L` and `ν'` only (the form of the
premise `hA` of `Matrix.l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le`
at `M = G⁻¹ + E`). The premise of
`exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette` is
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette`. -/
theorem exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette_le
    [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ κ₀ c_g c_K lam lamK ϱ₀ : ℝ, 0 < K₃ ∧ 0 < κ₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧
      0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ e₀ t ν' : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 + 4 * Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      0 < ν' → 2 * ν' ≤ t → 2 * Fintype.card ι * Real.log L ≤ ν' / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (o : List ι),
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ n → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          κ₀ / layerScale L k Ω p.site ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        e₀ →
      IsUnit (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val) ∧
      (blockSchurNorm (expWeight ν' (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹) *
          (multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
            (levelLineSumMatrix univ o L k Ω U) a + E.submatrix Subtype.val Subtype.val)⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((layerScale L k Ω i.1.1.1 : ℝ) : ℂ)⁻¹)) : ℝ) ≤
        2 * K₃ * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L ν' :=
  exists_blockSchurNorm_scale_inv_mul_inv_multiscaleOneFormOperator_add_le_of_plaquette ι κ hL ha
    (exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_plaquette ι κ hL ha)

end LatticeGauge.Multiscale
