/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageOperator
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormOperatorDecay

/-!
# The operator of the `1`-forms with the print's averages and a part `E` is bounded below

AGAINST THE PRINT'S SETTING, FIRST: the print's operator `G⁻¹ = Δ_π + D R D* + Q* a Q`
(T. Bałaban, CMP 99 (1985), 389, (3.122), p. 420) is taken with Dirichlet conditions on `Ω₀ᶜ`
(p. 417); here the first domain is the whole torus. The part `E` (the print's `Δ' - Δ'_π`,
(3.10), (3.120)) is a BINDER whose scaled block Schur norm is a PREMISE: the print bounds `Δ'_π`
by (3.131), p. 422, and calls it a small perturbation of `Δ_a`, p. 420. The averages are the
print's `Q'_j(U)` of (3.19) and the carrier's block-sum averages, a READING of `Q_j(U)` of (3.15);
the hypothesis on the background is the plaquettes only, weaker than (3.35).

* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum`
  (REDUCTION, the premise named first: `𝒩_ν(S E S) ≤ (2 K₃)⁻¹`):
  `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, (T + E) v⟩`, the constants before the volume, the depth, the domains,
  the contour family, the background, the rate `ν` and `E`.
-/

@[expose] public section

open Finset Matrix SimpleGraph Filter
open scoped Real Topology NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- REDUCTION, THE PREMISE NAMED FIRST: the scaled block Schur norm of the part `E` at a rate
`ν ≥ 0` is at most `(2 K₃)⁻¹`, `𝒩_ν(S E S) ≤ (2 K₃)⁻¹` with `S` the scale of the base site — the
print's `Δ' - Δ'_π` of (3.10), (3.120) of T. Bałaban, CMP 99 (1985), 389, bounded by the print
through (3.131), p. 422, is a small perturbation of `Δ_a` (p. 420); its bound for the actual `E`
is not proved here. Said first: the print's operator `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.122),
p. 420, is on `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` (p. 417); here the first domain is the whole
torus. The averaging of the gauge functions is the print's `Q'_j(U)` of (3.18)–(3.19), p. 393, in
the adjoint representation `R` of a trace-orthonormal basis of `selfAdjoint A`; the line sums are
the carrier's block-sum averages `Q^B_{K-j}(U)` (a READING of `Q_j(U)` of (3.15)), the matrix `Q`
given by its entries; the hypothesis on the background is the plaquettes only, in the place of
(3.35); the volume hypotheses `4 L^k ≤ L^K N`, `2 ((2 d + 3) L + 1) ≤ L N`, `2 (8 d + 7) ≤ N`;
`L ≥ 3`. NO PRINTED COUNTERPART: Theorem 3.11 (p. 416) of the print is qualitative.

**The operator of the `1`-forms with the print's averages plus a part `E` of small scaled block
Schur norm is bounded below in the scale norm, uniformly**: for `L ≥ 3` and `a > 0` there are
`K₃ > 0`, `ϱ₀` and `ε₁ > 0`, bound after `L`, `b`, `τ`, `a` and before `N`, `K`, `k`, `Ω`, `o`,
`ϱ`, `F`, `U`, `Q`, `ν`, `E` and `v` (so the threshold `(2 K₃)⁻¹` of the premise is bound with
`K₃`), such that on every multiscale geometry of depth `k ≤ K` on the tower torus separated by
`ϱ ≥ ϱ₀`, for every contour family, at every `U` with `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, for the matrix
`Q` of the print's line sums, every rate `ν ≥ 0`, every matrix `E` on the links of the torus with
`𝒩_ν(S E S) ≤ (2 K₃)⁻¹` and every `v` on the `1`-form coordinates of the torus,
`∑ ℓ⁻² ‖v‖² ≤ 2 K₃ Re ⟨v, (T + E) v⟩`, `T` the operator of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum`: its
lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T v⟩` and
`|Re ⟨v, E v⟩| ≤ 𝒩_ν(S E S) ∑ ℓ⁻² ‖v‖²`
(`abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm`). -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_gaugeAverage_towerLevelLineSum
    {A : Type*} [CStarAlgebra A] [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₁ : ℝ, 0 < K₃ ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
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
      ∀ ν : ℝ, 0 ≤ ν →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω x.1.1)
          (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω x.1.1)
          (diagonal (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω x.1.1 : ℂ)) * E *
            diagonal (fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω x.1.1 : ℂ))) : ℝ) ≤ (2 * K₃)⁻¹ →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          2 * K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦
              selfAdjoint.adjointColour b τ hτ hb (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τ hτ hb))) Q a +
              E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum
      (ι := ι) (κ := κ) hL b hτ hb ha
  refine ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU
    Q hQ ν hν E hE v ↦ ?_⟩
  have h1 := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU Q hQ v
  have h2 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν E v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right hE hS))
  have k1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * K₃)
  have k2 : 2 * K₃ * ((2 * K₃)⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) =
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * K₃ : ℝ) ≠ 0), one_mul]
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

end LatticeGauge.Multiscale
