/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedLiftEnergy
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ApproximateRightInverse

/-!
# The effective form of the print's averages at a background, uniformly in the depth

T. Bałaban, CMP 99 (1985), 389, p. 422: "The operators `(QGQ*)⁻¹`, or `(QG₁Q*)⁻¹`, can be
analyzed in the same way as the operator `(Q'G'²Q'*)⁻¹`. We will not repeat these considerations
here, let us write only bounds", and the kernel bound (3.132)
`|(QGQ*)⁻¹(y, y')| ≤ O(1) (L^j η)⁻² (L^{j'} η)⁻ᵈ e^{-δ₁ d(y, y')}`; with Theorem 3.3 for `G` it
gives (3.133) for `H B = G Q* (Q G Q*)⁻¹ B` (3.126), p. 420, and CMP 102 (1985), 277, (46),
p. 285. The considerations referred to are the parametrix of the local inverses on the cubes
and its Neumann series, (3.95)–(3.96), p. 411, and Theorem 3.9, p. 413, for `(Q'G'²Q'*)⁻¹`.

Here the energy form of (3.132): `⟨B, (Q G Q*)⁻¹ B⟩ = min_{Q y = B} ⟨y, G⁻¹ y⟩`
(`Matrix.IsHermitian.dotProduct_mulVec_constrainedMinimizer_inv`), so the bound of `(Q G Q*)⁻¹`
from above is exactly a lift of `B` of bounded energy; the lower bound of `G⁻¹` bounds
`(Q G Q*)⁻¹` from below only. An approximate lift `J` at the background, `Q J` within `δ < 1` of
the identity in the weights `W_j = (L^j)^{-(d+4)}` of the sum-normalised rows, with its energy at
most `c` times the weighted norm, gives an exact one of energy at most `c (1 - δ)⁻²` times it
(`Matrix.isUnit_mul_and_re_star_dotProduct_mulVec_mul_inv_le`).

WEAKER THAN THE PRINT, FIRST: the quadratic form of `(Q G Q*)⁻¹`, not its kernel (no exponential
decay); the scaled `L²` norm of `H B`, not the pointwise norm of (46), and no gradient clause; the
first domain is the torus; the part `Δ' - Δ'_π` of the print's operator ((3.10), (3.120)) is
absent; the hypothesis on the background is the plaquettes only, in the place of (3.35)–(3.36);
the line sums are the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15).

* `exists_re_dotProduct_inv_le_and_constrainedMinimizer_le_towerLevelLineSum_of_approx`
  (REDUCTION, the premise named first: an approximate lift at the background with its energy,
  the constants first): `⟨B, (Q G Q*)⁻¹ B⟩ ≤ C ∑ W ‖B‖²` and `∑ ℓ⁻² ‖H B‖² ≤ K₃ C ∑ W ‖B‖²`,
  `K₃` and `C` before the volume, the depth, the domains, the contour family and the background.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.95)–(3.96), p. 411, (3.122)–(3.133), pp. 420–422.
* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (45)–(46), p. 285.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- REDUCTION, THE PREMISE NAMED FIRST: `hlift`, an approximate lift at the background, in the
text of the statement that will discharge it, its constants `c ≥ 0`, `0 ≤ δ < 1`, `ϱ₁`, `ε₂ > 0`
first: on every tower, multiscale geometry, contour family and field with
`‖U(∂p) - 1‖ ≤ ε₂ ℓ(p)⁻²`, there is `J` with
`∑ W ‖(Qs J y - y)_r‖² ≤ δ² ∑ W ‖y_r‖²` and `Re ⟨J z, T J z⟩ ≤ c ∑ W ‖z_r‖²`,
`W_r = (L^{j_r})^{-(d+4)}` (`levelBondWeight d L j 1`). NO PRINTED COUNTERPART for the premise:
the print proves no bound of `(Q G Q*)⁻¹` (T. Bałaban, CMP 99 (1985), 389, p. 422, "We will not
repeat these considerations here"). Said first: the first domain is the torus; WEAKER THAN THE
PRINT: the quadratic form of `(Q G Q*)⁻¹`, not the kernel bound (3.132), p. 422; the scaled `L²`
norm of `H B`, not the pointwise norm of CMP 102 (46), p. 285; no gradient clause; the part
`Δ' - Δ'_π` absent; the plaquettes only; the line sums a READING of `Q_j(U)` of (3.15).

**The print's effective form at a background is bounded by the weights of the rows, and the
print's `H` by the same weights, uniformly in the depth**: under `hlift`, there are `K₃ > 0`,
`C ≥ 0`, `ϱ₀`, `ε₁ > 0`, bound after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`,
`F`, `U`, `Q`, `T`, `Qs` and `B` (`K₃` the constant of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`,
`C = c (1 - δ)⁻²`), such that for `T` the operator of the `1`-forms of the torus with the print's
averages, `Qs` the line sums on the `1`-forms, `H = T⁻¹ Qsᴴ (Qs T⁻¹ Qsᴴ)⁻¹` (CMP 99 (3.126)) and
every `B` on the bonds of the levels: `Re ⟨B, (Qs T⁻¹ Qsᴴ)⁻¹ B⟩ ≤ C ∑ W ‖B‖²` (the energy form of
(3.132)) and `∑ ℓ⁻² ‖H B‖² ≤ K₃ C ∑ W ‖B‖²` (the energy form of (46)). -/
theorem exists_re_dotProduct_inv_le_and_constrainedMinimizer_le_towerLevelLineSum_of_approx
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a)
    (hlift : ∃ c δ ϱ₁ ε₂ : ℝ, 0 ≤ c ∧ 0 ≤ δ ∧ δ < 1 ∧ 0 < ε₂ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₁ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₂ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
          (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      T = multiscaleOneFormOperator univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) Q a →
      ∀ Qs : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      Qs = Q.submatrix id Subtype.val →
      ∃ J : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
        (∀ y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
          ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖((Qs * J) *ᵥ y - y) r‖ ^ 2 ≤
            δ ^ 2 * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖y r‖ ^ 2) ∧
        ∀ z : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
          RCLike.re (star (J *ᵥ z) ⬝ᵥ (T *ᵥ (J *ᵥ z))) ≤
            c * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖z r‖ ^ 2) :
    ∃ K₃ C ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 ≤ C ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) (((ι → ZMod
          (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ T : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      T = multiscaleOneFormOperator univ L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τ hτ hb))) Q a →
      ∀ Qs : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) ℂ,
      Qs = Q.submatrix id Subtype.val →
      ∀ B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
        RCLike.re (star B ⬝ᵥ (Qs * T⁻¹ * Qsᴴ)⁻¹ *ᵥ B) ≤
            C * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖B r‖ ^ 2 ∧
          ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ *
              ‖(Matrix.constrainedMinimizer T⁻¹ Qs *ᵥ B) i‖ ^ 2 ≤
            K₃ * C * ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖B r‖ ^ 2 := by
  obtain ⟨c, δ, ϱ₁, ε₂, hc, hδ0, hδ, hε₂, Hlift⟩ := hlift
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_constrainedMinimizer_le_gaugeAverage_towerLevelLineSum
      (ι := ι) (κ := κ) hL b hτ hb ha
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨K₃, c * ((1 - δ)⁻¹) ^ 2, max ϱ₀ ϱ₁, min ε₁ ε₂, hK₃, mul_nonneg hc (sq_nonneg _),
    lt_min hε₁ hε₂, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU Q hQ T hT Qs
      hQs B ↦ ?_⟩
  have hU₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hU₂ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  obtain ⟨J, hJ, hE⟩ := Hlift N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ (le_of_max_le_right hϱ)
    hsep F hF U hU₂ Q hQ T hT Qs hQs
  have hω : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      0 < levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 := fun r ↦ by
    rw [levelBondWeight]
    exact div_pos one_pos (pow_pos (pow_pos hL0 _) _)
  obtain ⟨-, hQJ, hT'⟩ := Matrix.isUnit_mul_and_re_star_dotProduct_mulVec_mul_inv_le
    (ω := fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      levelBondWeight (Fintype.card ι) L r.1.1.1.1 1) hω hδ0 hδ hJ hc hE
  have hy : Qs *ᵥ ((J * (Qs * J)⁻¹) *ᵥ B) = B := by
    rw [mulVec_mulVec, hQJ, one_mulVec]
  have hpsd : T.PosSemidef := by
    rw [hT]
    exact posSemidef_multiscaleOneFormOperator univ _ _ Q ha.le
  have hlow : RCLike.re (star ((J * (Qs * J)⁻¹) *ᵥ B) ⬝ᵥ (T *ᵥ ((J * (Qs * J)⁻¹) *ᵥ B))) ≤
      c * ((1 - δ)⁻¹) ^ 2 *
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 * ‖B r‖ ^ 2 := hT' B
  have heff : RCLike.re (star B ⬝ᵥ (Qs * T⁻¹ * Qsᴴ)⁻¹ *ᵥ B) ≤
      RCLike.re (star ((J * (Qs * J)⁻¹) *ᵥ B) ⬝ᵥ (T *ᵥ ((J * (Qs * J)⁻¹) *ᵥ B))) := by
    rw [← hpsd.isHermitian.dotProduct_mulVec_constrainedMinimizer_inv Qs B]
    exact hpsd.re_dotProduct_mulVec_constrainedMinimizer_inv_le Qs hy
  obtain ⟨-, H2⟩ := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ (le_of_max_le_left hϱ) hsep F hF U
    hU₁ Q hQ T hT Qs hQs B
  refine ⟨heff.trans hlow, (H2 _ hy).trans ?_⟩
  rw [mul_assoc K₃]
  exact mul_le_mul_of_nonneg_left hlow hK₃.le

end LatticeGauge.Multiscale
