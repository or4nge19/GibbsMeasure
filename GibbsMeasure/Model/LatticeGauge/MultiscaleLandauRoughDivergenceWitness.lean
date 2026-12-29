/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauRoughDivergence
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness

/-!
# A joint witness of the cell sum from decaying sources to growing outputs

* `exists_blockOfOrigin_cell_bond_pow_inv_joint`: every premise of
  `norm_apply_le_of_forall_cell_bond_pow_inv` holds together on the torus `(ℤ/4)^ι` with the
  multiscale geometry of depth `1` whose finest domain is the block of side `2` of the origin
  (`isMultiscaleGeometry_blockOfOrigin`; its scales are not constant, `ℓ(0) = 2`,
  `ℓ(2, …, 2) = 1`), at `q = 1`, `s = 2` (a source of `X₋₁` sent into `X₁`), the multiplication of
  the colour vectors by `ℓ²` as the linear map and the source `J(x, μ) = ℓ(x)⁻¹ e^{-D(x, 0)}` at the
  rate `λ = 1`.

A separate module, so that the module of the cell sum does not import the geometry of the block of
the origin.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Joint witness of `norm_apply_le_of_forall_cell_bond_pow_inv` at the block of the origin**:
on the torus `(ℤ/4)^ι` with the multiscale geometry `Ω` of depth `1` whose finest domain is the
block of side `2` of the origin (`isMultiscaleGeometry_blockOfOrigin`), the source
`J(x, μ) = ℓ(x)⁻¹ e^{-D(x, 0)}` (one colour) and `T` the multiplication of the colour vectors by
`ℓ(x)²`, every premise of `norm_apply_le_of_forall_cell_bond_pow_inv` holds together at `q = 1`,
`s = 2`, `B = 1`, `r = 3`, `b = 1`, `λ = 1`, `ϱ = 4 d + 2`, `A = 1` and `c₀ = 0` (discharged in the
proof), and its conclusion gives `‖ℓ(x)² J(x, ·)‖ ≤ C ℓ(x) e^{-D(x, 0)}` with `C > 0`: a source of
`X₋₁` is sent into `X₁`. Exercises: (i) PREMISE SATISFIABILITY of every premise of the cell sum;
(iii) NON-DEGENERACY: the scales are not constant (`ℓ(0) = 2`, `ℓ(2, …, 2) = 1`, stated), the
rate `λ = 1` is positive and `J ≠ 0` (stated). Not (ii): at this `T` the conclusion is the
elementary `ℓ² ℓ⁻¹ = ℓ`. -/
theorem exists_blockOfOrigin_cell_bond_pow_inv_joint [Nonempty ι]
    (Ω : ℕ → Finset (ι → ZMod 4))
    (hΩ : Ω = fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod 4 ↦ blockCorner 2 1 x = 0) else univ)
    (J : ((ι → ZMod 4) × ι) × Unit → ℂ)
    (hJ : ∀ e, J e = (((layerScale 2 1 Ω e.1.1)⁻¹ * Real.exp (-layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod 4)))
        ((2 : ℕ) : ℝ) 1 Ω e.1.1 0) : ℝ) : ℂ)) :
    layerScale 2 1 Ω 0 = 2 ∧ layerScale 2 1 Ω (fun _ ↦ ((2 : ℕ) : ZMod 4)) = 1 ∧ J ≠ 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ w : (ι → ZMod 4) × ι,
        ‖((layerScale 2 1 Ω w.1 ^ 2 : ℝ) : ℂ) • euclideanField J w‖ ≤
          C * layerScale 2 1 Ω w.1 * Real.exp (-layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod 4)))
              ((2 : ℕ) : ℝ) 1 Ω w.1 0) := by
  have hgeom : IsMultiscaleGeometry 2 1 Ω := by
    rw [hΩ]
    exact isMultiscaleGeometry_blockOfOrigin (by norm_num) (by norm_num)
  have hlay : layer 1 Ω 0 = 1 ∧ layerCorner 2 1 Ω 0 = 0 ∧
      layer 1 Ω (fun _ ↦ ((2 : ℕ) : ZMod 4)) = 0 := by
    rw [hΩ]
    exact layer_blockOfOrigin (by norm_num) (by norm_num)
  have hlog : Real.log ((2 : ℕ) : ℝ) ≤ 1 :=
    calc Real.log ((2 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
  -- the linear map: the colour vectors multiplied by `ℓ²`
  let T : (((ι → ZMod 4) × ι) × Unit → ℂ) →ₗ[ℂ] ((ι → ZMod 4) × ι → EuclideanSpace ℂ Unit) :=
    (LinearMap.pi fun w : (ι → ZMod 4) × ι ↦ ((layerScale 2 1 Ω w.1 ^ 2 : ℝ) : ℂ) •
      (LinearMap.proj w : ((ι → ZMod 4) × ι → EuclideanSpace ℂ Unit) →ₗ[ℂ]
        EuclideanSpace ℂ Unit)) ∘ₗ euclideanFieldLinearMap ((ι → ZMod 4) × ι) Unit
  have hTapp : ∀ (J' : ((ι → ZMod 4) × ι) × Unit → ℂ) (w : (ι → ZMod 4) × ι),
      T J' w = ((layerScale 2 1 Ω w.1 ^ 2 : ℝ) : ℂ) • euclideanField J' w := fun _ _ ↦ rfl
  -- its cell bound at `s = 2`, `B = 1`, `r = 3`
  have hT : ∀ (c : ι → ZMod 4) (hc : layerCorner 2 1 Ω c = c)
      (J' : ((ι → ZMod 4) × ι) × Unit → ℂ) (H : ℝ), 0 ≤ H →
      (∀ e, J' e ≠ 0 → layerCorner 2 1 Ω e.1.1 = c) →
      (∀ w, ‖euclideanField J' w‖ ≤ H) → ∀ z : (ι → ZMod 4) × ι,
        ‖T J' z‖ ≤ 1 * layerScale 2 1 Ω z.1 ^ 2 *
          Real.exp (-(3 * infLayerDist 2 1 Ω (cellSites 2 1 Ω c) (cellSites_nonempty hc)
            z.1)) * H := by
    intro c hc J' H hH hsupp hbd z
    have hℓ : 0 < layerScale 2 1 Ω z.1 := layerScale_pos (by norm_num) _
    rw [hTapp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hz : layerCorner 2 1 Ω z.1 = c
    · rw [infLayerDist_eq_zero (cellSites_nonempty hc)
        (show z.1 ∈ cellSites 2 1 Ω c from mem_filter.2 ⟨mem_univ _, hz⟩), mul_zero, neg_zero,
        Real.exp_zero, mul_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hbd z) (by positivity)
    · have h0 : euclideanField J' z = 0 := by
        ext i
        by_contra h
        exact hz (hsupp (z, i) (by simpa [euclideanField] using h))
      rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) hH
  -- the source: `X₋₁` at the rate `1`, `A = 1`, `c₀ = 0`
  have hJ' : ∀ w : (ι → ZMod 4) × ι, ‖euclideanField J w‖ ≤
      1 * (layerScale 2 1 Ω w.1 ^ 1)⁻¹ * Real.exp (-(1 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod 4)))
          ((2 : ℕ) : ℝ) 1 Ω w.1 0)) := by
    intro w
    have hℓ : 0 < layerScale 2 1 Ω w.1 := layerScale_pos (by norm_num) _
    have hw : ‖euclideanField J w‖ = ‖J (w, ())‖ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
      rfl
    rw [hw, hJ, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos (inv_pos.2 hℓ) (Real.exp_pos _)).le]
    simp only [pow_one, one_mul, le_refl]
  have hS := layerSumConst_pos (Fintype.card ι) 2 (by norm_num)
    (show (0 : ℝ) < 3 - 1 - 1 by norm_num)
  refine ⟨?_, ?_, ?_, 1 * ((2 : ℕ) : ℝ) ^ 1 * Real.exp (2 * 1 * Fintype.card ι) *
      (Real.exp ((3 - 1 - 1) * Fintype.card ι) * layerSumConst (Fintype.card ι) 2 (3 - 1 - 1)) * 1,
      mul_pos (mul_pos (mul_pos (mul_pos one_pos (pow_pos (by norm_num) 1)) (Real.exp_pos _))
        (mul_pos (Real.exp_pos _) hS)) one_pos, fun w ↦ ?_⟩
  · rw [layerScale, hlay.1]
    norm_num
  · rw [layerScale, hlay.2.2]
    norm_num
  · intro h
    have h0 := congrFun h (((0 : ι → ZMod 4), Classical.arbitrary ι), ())
    rw [hJ, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact (mul_pos (inv_pos.2 (layerScale_pos (by norm_num) _)) (Real.exp_pos _)).ne' h0
  · have hcorner : 2 * (Fintype.card ι : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤
        (3 - 1 - 1) / 2 * (4 * (Fintype.card ι : ℝ) + 2 - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
      refine h1.trans ?_
      linarith
    have key := norm_apply_le_of_forall_cell_bond_pow_inv (ϱ := 4 * (Fintype.card ι : ℝ) + 2)
      hgeom (fun j _ h2 ↦ absurd h2 (by omega)) (by linarith) T Prod.fst (s := 2) (B := 1)
      (r := 3) (b := 1) zero_le_one zero_le_one hT 1 (by norm_num)
      (by rw [Nat.cast_one]; linarith) (lam := 1) zero_le_one (by norm_num)
      hcorner 0 J zero_le_one hJ' w
    rw [hTapp] at key
    refine key.trans_eq ?_
    simp only [Nat.reduceSub, pow_one, one_mul]

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_blockOfOrigin_cell_bond_pow_inv_joint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockOfOrigin_cell_bond_pow_inv_joint
