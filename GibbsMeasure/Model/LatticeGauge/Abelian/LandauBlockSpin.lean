/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurPosDef
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauCoercive
public import GibbsMeasure.Model.LatticeGauge.BlockSpinLieAlgebra

/-!
# The Gaussian block-spin step at the Landau-gauge form, with a proved coercivity constant

The harmonic coercivity of the coarse operator `Matrix.penaltySchur A Q b` takes the
coercivity constant `μ` of the fine operator `A` as a premise. Here `A` is T. Bałaban's
Landau-gauge form `𝒜 = ∂*∂ + ∂ R ∂* + a Q*Q` (CMP 95 (1984), 17, (1.69): the Gaussian form of the
fine field in Landau gauge, with the penalty of the averages already integrated), and `μ` is
proved:

* **fixed volume** (`exists_pos_mul_dotProduct_le_landauForm`,
  `exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauForm`): the form
  `landauForm ι L N a` of the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι` is positive definite for
  `a > 0` (`posDef_landauForm`, CMP 95 (1.72)–(1.74)), so `μ ‖x‖² ≤ ⟨x, 𝒜 x⟩` for some `μ > 0`
  by finite dimension, and for every average `Q` with `‖Q x‖² ≤ c ‖x‖²` and every penalty `b > 0`
  the coarse operator has `(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`; with `Q` the abelian block average
  itself and its Schur constant
  (`inv_add_mul_inv_mul_le_penaltySchur_landauForm_blockAverageMatrix`);
* **uniformly in the number of steps `k` and the volume** (CMP 95 (1.90), at `U = 1`): the `k`-step
  Landau form of the straight-line average and the block mean on `(ℤ/L^k N)^ι` has
  `γ L^{-2k} ‖x‖² ≤ ⟨x, 𝒜 x⟩`, `γ = landauCoercivityConst ι a` depending on `d` and `a` only
  (`landauCoercivityConst_mul_inv_sq_mul_le_landauFormOf_iter`, from
  `landauCoercivityConst_mul_le_landauFormOf_iter` by dropping `γ ⟨x, Δ_v x⟩ ≥ 0`); hence
  `(b⁻¹ + c γ⁻¹ L^{2k})⁻¹ ‖v‖² ≤ ⟨v, D v⟩`
  (`inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauFormOf_iter`), and, with the penalty
  `b = β L^{-2k}` in the units of the finest lattice, the **scaled** bound
  `(β⁻¹ + c γ⁻¹)⁻¹ ‖v‖² ≤ L^{2k} ⟨v, D v⟩`, uniform in `k` and `N`
  (`inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter`).

The fixed-volume `μ` depends on `L`, `N` and `a`; the uniform one is the explicit `γ L^{-2k}`.
The background is flat (`U = 1`); a background field (CMP 99) is not here.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Fixed volume -/

section Fixed

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The Landau-gauge form is coercive**: for `a > 0` there is `μ > 0` with
`μ ‖x‖² ≤ ⟨x, 𝒜_a x⟩`, `𝒜_a = landauForm ι L N a` (finite dimension and `posDef_landauForm`). -/
theorem exists_pos_mul_dotProduct_le_landauForm {a : ℝ} (ha : 0 < a) :
    ∃ μ > 0, ∀ x : LatticeLink (ι → ZMod (L * N)) ι → ℝ,
      μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (landauForm ι L N a *ᵥ x) :=
  (posDef_landauForm (ι := ι) (L := L) (N := N) ha).exists_pos_mul_dotProduct_le

/-- **The Gaussian block-spin step at the Landau-gauge form, `μ` proved** (fixed volume): for
`a > 0`, every average `Q` from the links of `(ℤ/LN)^ι` with `‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and every
penalty `b > 0` there is `μ > 0` with `μ ‖x‖² ≤ ⟨x, 𝒜_a x⟩` and
`(b⁻¹ + c μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`, `D = penaltySchur 𝒜_a Q b`. -/
theorem exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauForm {κ : Type*}
    [Fintype κ] [DecidableEq κ] {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (Q : Matrix κ (LatticeLink (ι → ZMod (L * N)) ι) ℝ)
    (hQ : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    ∃ μ > 0, (∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (landauForm ι L N a *ᵥ x)) ∧
      ∀ v, (b⁻¹ + c * μ⁻¹)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (penaltySchur (landauForm ι L N a) Q b *ᵥ v) :=
  Matrix.PosDef.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur
    (posDef_landauForm (ι := ι) (L := L) (N := N) ha) Q hb hc hQ

/-- **The instance with the block average of the form**: the abelian block average
`Q = blockAverageMatrix ι L N` (the linear part, in every Lie coordinate, of every member of
`IsBlockAverage`) with its Schur constant `κ = R · d R`, `R = 2 (2 d L + 2 L)`. -/
theorem inv_add_mul_inv_mul_le_penaltySchur_landauForm_blockAverageMatrix {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ μ > 0, (∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (landauForm ι L N a *ᵥ x)) ∧
      ∀ v, (b⁻¹ + 2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * μ⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
        v ⬝ᵥ (penaltySchur (landauForm ι L N a) (blockAverageMatrix ι L N) b *ᵥ v) :=
  exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauForm ha hb (by positivity)
    (blockAverageMatrix ι L N) fun x ↦ by
      simpa only [dotProduct, ← sq] using LatticeGauge.sum_sq_blockAverageMatrix_mulVec_le x

end Fixed

/-! ### Uniformly in the number of steps and the volume -/

section Uniform

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The `k`-step Landau form is coercive with the explicit constant `γ L^{-2k}`** (T. Bałaban,
CMP 95 (1984), 17, (1.90), at `U = 1`, in the units of the finest lattice):
`γ L^{-2k} ‖x‖² ≤ ⟨x, 𝒜 x⟩` on `(ℤ/L^k N)^ι`, `𝒜 = ∂*∂ + ∂ R ∂* + a L^{k(d-4)} Q_k*Q_k` with the
`k`-step straight-line average and block mean, `γ = landauCoercivityConst ι a > 0` independent
of `k` and `N`. -/
theorem landauCoercivityConst_mul_inv_sq_mul_le_landauFormOf_iter (k : ℕ) {a : ℝ} (ha : 0 < a)
    (x : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    landauCoercivityConst ι a * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (landauFormOf (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
        (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) *ᵥ x) := by
  have hc := landauCoercivityConst_mul_le_landauFormOf_iter (ι := ι) (L := L) (N := N) k ha x
  have hlap : 0 ≤ x ⬝ᵥ (laplacianFormOf (curlMatrix ι (towerSize L N k))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
        (Pi.single · 1)))
      (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k)) 0 *ᵥ x) := by
    have hpos := (Matrix.posSemidef_conjTranspose_mul_self (curlMatrix ι (towerSize L N k))).add
      (Matrix.posSemidef_self_mul_conjTranspose (LinearMap.toMatrix'
        (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι) (Pi.single · 1))))
    simpa only [laplacianFormOf, zero_smul, add_zero,
      conjTranspose_eq_transpose_of_trivial, star_trivial] using
      hpos.dotProduct_mulVec_nonneg x
  have hγ := landauCoercivityConst_pos ι a
  nlinarith [mul_nonneg hγ.le hlap]

/-- **The Gaussian block-spin step at the `k`-step Landau form, uniformly in `k` and `N`**: for
every average `Q` from the links of `(ℤ/L^k N)^ι` with `‖Q x‖² ≤ c ‖x‖²`, `c ≥ 0`, and every
penalty `b > 0`, the coarse operator `D = penaltySchur 𝒜 Q b` has
`(b⁻¹ + c (γ L^{-2k})⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`, `γ = landauCoercivityConst ι a`. -/
theorem inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauFormOf_iter (k : ℕ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (Q : Matrix κ (LatticeLink (ι → ZMod (towerSize L N k)) ι) ℝ)
    (hQ : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)) (v : κ → ℝ) :
    (b⁻¹ + c * (landauCoercivityConst ι a * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹)⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (penaltySchur (landauFormOf (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
        (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4)) Q b *ᵥ v) := by
  have hℓ : (0 : ℝ) < (((L ^ k : ℕ) : ℝ)) ^ 2 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (NeZero.pos L) k)
    positivity
  have hμ : 0 < landauCoercivityConst ι a * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹ :=
    mul_pos (landauCoercivityConst_pos ι a) (inv_pos.2 hℓ)
  exact inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur hb hμ hc
    (fun x ↦ landauCoercivityConst_mul_inv_sq_mul_le_landauFormOf_iter k ha x) hQ v

/-- **The scaled block-spin bound at the `k`-step Landau form, uniform in `k` and `N`**: with the
penalty `b = β L^{-2k}`, `β > 0` (the penalty `β` of the coarse units in the units of the finest
lattice), `(β⁻¹ + c γ⁻¹)⁻¹ ‖v‖² ≤ L^{2k} ⟨v, D v⟩`, `γ = landauCoercivityConst ι a`. -/
theorem inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter (k : ℕ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {a β c : ℝ} (ha : 0 < a) (hβ : 0 < β) (hc : 0 ≤ c)
    (Q : Matrix κ (LatticeLink (ι → ZMod (towerSize L N k)) ι) ℝ)
    (hQ : ∀ x, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)) (v : κ → ℝ) :
    (β⁻¹ + c * (landauCoercivityConst ι a)⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
      (((L ^ k : ℕ) : ℝ)) ^ 2 * (v ⬝ᵥ (penaltySchur (landauFormOf
        (curlMatrix ι (towerSize L N k))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
          (Pi.single · 1)))
        (LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k))
        (LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k))
        (a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4)) Q
          (β * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹) *ᵥ v)) := by
  have hℓ : (0 : ℝ) < (((L ^ k : ℕ) : ℝ)) ^ 2 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos (NeZero.pos L) k)
    positivity
  have H := inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauFormOf_iter k ha
    (mul_pos hβ (inv_pos.2 hℓ)) hc Q hQ v
  have he : (β * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹)⁻¹ +
      c * (landauCoercivityConst ι a * ((((L ^ k : ℕ) : ℝ)) ^ 2)⁻¹)⁻¹ =
      (((L ^ k : ℕ) : ℝ)) ^ 2 * (β⁻¹ + c * (landauCoercivityConst ι a)⁻¹) := by
    simp only [mul_inv, inv_inv]
    ring
  rw [he, mul_inv, mul_assoc, inv_mul_le_iff₀ hℓ] at H
  exact H

end Uniform

end LatticeGauge.Abelian

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Abelian.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Abelian.exists_pos_inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauForm

/-- info:
'LatticeGauge.Abelian.inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Abelian.inv_add_mul_inv_mul_le_sq_mul_dotProduct_penaltySchur_landauFormOf_iter

/-- info:
'LatticeGauge.Abelian.exists_pos_mul_dotProduct_le_landauForm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_pos_mul_dotProduct_le_landauForm

/-- info:
'LatticeGauge.Abelian.inv_add_mul_inv_mul_le_penaltySchur_landauForm_blockAverageMatrix'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Abelian.inv_add_mul_inv_mul_le_penaltySchur_landauForm_blockAverageMatrix

/-- info:
'LatticeGauge.Abelian.landauCoercivityConst_mul_inv_sq_mul_le_landauFormOf_iter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.landauCoercivityConst_mul_inv_sq_mul_le_landauFormOf_iter

/-- info:
'LatticeGauge.Abelian.inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauFormOf_iter'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Abelian.inv_add_mul_inv_mul_le_dotProduct_penaltySchur_landauFormOf_iter
