/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowContourInstance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLift
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionEntry

/-!
# The coarse covariance of the print's `G₀` at a curved background

T. Bałaban, CMP 99 (1985), 389. The coarse form of the print's `G` through `G₀`
(`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq`: `(Qb G Qbᴴ)⁻¹` through
`(Qb G₀ Qbᴴ)⁻¹`, with `G⁻¹ = Δ_π + D R D* + Q* a Q` below (3.122), p. 420, `G₀ = Δ_a⁻¹`, p. 421,
and `(Q G Q*)⁻¹` of (3.126), p. 420) has the premise `hS`: `Qb G₀ Qbᴴ` is invertible. It is
proved here at every background with small plaquettes, at the print's averages, from a right
inverse of the averages:

* `le_towerSize_of_twelve_mul_add_le`, `exists_pos_rowsRightInverse_smallness`: the volume
  conditions from one lower bound on the base of the tower; the comparison parameter and the
  plaquette smallness at which the budget of the framed exact lift holds;
* `exists_towerLevelLineSum_mul_eq_one_of_plaquette`: the print's averages on the bonds of the
  levels have a right inverse on all links of the torus at every background with small
  plaquettes;
* `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`: `hB`, `hK`, `hQD`, `hT` and
  `hS` hold together at every background with small plaquettes, the constants first;
* `exists_pullbackGauge_coarse_eq_of_plaquette`: at every background with small plaquettes, every
  premise discharged, the pulled form `G⁻¹` is positive definite, `G` has the closed form through
  `G₀` and `(Qb G Qbᴴ)⁻¹ = (Qb G₀ Qbᴴ)⁻¹ + Hᴴ (Δ P) N (Δ P)ᴴ H`;
* `exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette` (REDUCTION to the bound of
  the multiplier of `Ξ`): `Δ' - Ξ` is Hermitian and has the sup form that the class of rows asks
  of its part `E`, at small plaquettes;
* `gaugeComplementHessian_premises_curved_witness`: THE JOINT WITNESS: at the `2 × 2` matrices,
  every depth, the geometry whose domains are the whole torus and a background whose plaquettes in
  one plane are not `1` at any site, all premises of the coarse form hold together.
* `pullbackGauge_coarse_eq_curved_witness`, `hessianCurlDefect_sub_supForm_curved_witness`: the
  coarse form at that curved background; the hypotheses of the reduction on `Δ' - Ξ` at a curved
  background with a nonzero real multiplier.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15). No printed
counterpart is claimed for the right inverse of the averages: it is the route taken here to `hS`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.126), pp. 417–420.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The volume conditions from one lower bound on the base of the tower**: if
`12 L + 16 d + 16 ≤ N` and `k ≤ K`, then `2 ((2 d + 3) L + 1) ≤ L N`, `2 (8 d + 7) ≤ N`,
`4 L^k ≤ L^K N` and `12 L^{k+1} + 2 ≤ L^K N` (`towerSize_eq`). -/
theorem le_towerSize_of_twelve_mul_add_le {L N : ℕ} [NeZero L] (d : ℕ) {k K : ℕ} (hkK : k ≤ K)
    (hN : 12 * L + 16 * d + 16 ≤ N) :
    2 * ((2 * d + 3) * L + 1) ≤ L * N ∧ 2 * (8 * d + 6 + 1) ≤ N ∧
      4 * L ^ k ≤ towerSize L N K ∧ 12 * L ^ (k + 1) + 2 ≤ towerSize L N K := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hpow : L ^ k ≤ L ^ K := Nat.pow_le_pow_right hL hkK
  have hK1 : 1 ≤ L ^ K := Nat.one_le_pow _ _ hL
  have e1 : L * (4 * d + 8) ≤ L * N := Nat.mul_le_mul_left L (by omega)
  have e2 : L * (4 * d + 8) = 4 * (d * L) + 8 * L := by ring
  have e3 : (2 * d + 3) * L = 2 * (d * L) + 3 * L := by ring
  have e4 : N * L ^ k ≤ N * L ^ K := Nat.mul_le_mul_left N hpow
  have e5 : 4 * L ^ k ≤ N * L ^ k := Nat.mul_le_mul_right _ (by omega)
  have e6 : L ^ (k + 1) = L ^ k * L := pow_succ L k
  have e7 : L ^ k * L ≤ L ^ K * L := Nat.mul_le_mul_right L hpow
  have e8 : L ^ K * (12 * L + 2) ≤ L ^ K * N := Nat.mul_le_mul_left _ (by omega)
  have e9 : L ^ K * (12 * L + 2) = 12 * (L ^ K * L) + 2 * L ^ K := by ring
  have e10 : N * L ^ K = L ^ K * N := mul_comm _ _
  rw [towerSize_eq]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **The comparison parameter and the plaquette smallness of the framed exact lift**: for every
`c` there are `q > 0` and `ε₃ > 0` such that for `0 ≤ ε ≤ ε₃` the budget `δ₁ + δ₂ < 1` of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows` holds at the plaquette constant
`κ₀ = c ε`, the comparison parameter `q`, a rate `σ` and a radius `R`: `δ₁² = Y κ₀²` with `Y`
depending on `d` and `L`, so `δ₁ < 1/2` at `ε₃ = (4 (Y c² + 1))⁻¹`; `δ₂ = q C₂ ≤ 1/2` at
`q = (2 (C₂ + 1))⁻¹`. -/
theorem exists_pos_rowsRightInverse_smallness (d L R : ℕ) (σ c : ℝ) :
    ∃ q ε₃ : ℝ, 0 < q ∧ 0 < ε₃ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₃ →
      √(((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3 * (c * ε)) *
          (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) * (14 * d * (L : ℝ) ^ 3 * (c * ε)))) +
      q * √(2 * d * layerSumConst d L σ * Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) < 1 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3) *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) * (14 * d * (L : ℝ) ^ 3)) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = √(2 * d * layerSumConst d L σ *
      Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ d * (1 + 2 * 6 ^ d)) * (12 ^ d * (1 + 12 ^ d)))) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hC0 : 0 ≤ C₂ := by rw [hC₂]; exact Real.sqrt_nonneg _
  have hYc : 0 ≤ Y * c ^ 2 := mul_nonneg hY0 (sq_nonneg c)
  refine ⟨(2 * (C₂ + 1))⁻¹, (4 * (Y * c ^ 2 + 1))⁻¹, by positivity, by positivity,
    fun ε hε0 hε ↦ ?_⟩
  rw [← hC₂]
  have hε1 : ε ≤ 1 := hε.trans (inv_le_one_of_one_le₀ (by linarith))
  have e : ((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3 * (c * ε)) *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) * (14 * d * (L : ℝ) ^ 3 * (c * ε))) =
      Y * c ^ 2 * ε ^ 2 := by
    rw [hY]
    ring
  have hsq : ε ^ 2 ≤ ε := by
    rw [sq]
    exact mul_le_of_le_one_right hε0 hε1
  have h1 : Y * c ^ 2 * ε ^ 2 ≤ Y * c ^ 2 * ε := mul_le_mul_of_nonneg_left hsq hYc
  have h2 : Y * c ^ 2 * ε ≤ Y * c ^ 2 * (4 * (Y * c ^ 2 + 1))⁻¹ :=
    mul_le_mul_of_nonneg_left hε hYc
  have h3 : Y * c ^ 2 * (4 * (Y * c ^ 2 + 1))⁻¹ < 1 / 4 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    linarith
  have hδ₁ : √(((d + 1) * (L : ℝ) ^ (d + 2) * (14 * d * (L : ℝ) ^ 3 * (c * ε)) *
      (2 * 6 ^ d * (1 + 2 * 6 ^ d))) *
        ((d + 1) * L * (1 + L) * (12 ^ d * (1 + 12 ^ d)) * (14 * d * (L : ℝ) ^ 3 * (c * ε)))) <
      1 / 2 := by
    have hq : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    rw [e, Real.sqrt_lt' (by norm_num), hq]
    linarith
  have hδ₂ : (2 * (C₂ + 1))⁻¹ * C₂ ≤ 1 / 2 := by
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389); all links of the
torus stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in
the place of (3.35); `L ≥ 3`; `b` is orthonormal for the real part of a positive trace `τ` (the
binders of the colour representation `Ad`, which the proof reads). No printed counterpart is
claimed: the right inverse is the route taken here to the invertibility of `Q G₀ Q*`.

**The print's averages have a right inverse at every background with small plaquettes**: for
`L ≥ 3` there are `ϱ₀`, `ε₁ > 0` and `ν₀`, depending on `d`, `L` and the colour algebra with `b`,
`τ`, bound before the volume, the depth, the geometry, the separation and the background, such
that on every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`, `N ≥ ν₀`, separated at
`ϱ ≥ ϱ₀`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, the matrix `Q` of the averages
on the bonds of the levels, read on all links of the torus, has a right inverse: `Q T = 1`.
Proof: the row comparison (2) of `exists_towerLevelLineSum_rows_of_plaquette` (at
`R = 2 (d + 1) L` and the comparison parameter of `exists_pos_rowsRightInverse_smallness`) is the
row hypothesis of the framed exact lift
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows` at the colour field `Ad ∘ W`,
whose plaquettes are at most `c_b ε₁ ℓ(p)⁻²`
(`norm_plaquetteHolonomy_adjointColour_comp_sub_one_le`); the rate of the read count is `σ = 1`
and the volume condition `12 L^{k+1} + 2 ≤ L^K N` is `le_towerSize_of_twelve_mul_add_le`. -/
theorem exists_towerLevelLineSum_mul_eq_one_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)
          (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
        Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ) * T = 1 := by
  obtain ⟨_KQ, _CΞ, -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨q, ε₃, hq, hε₃, Hδ⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    (2 * (Fintype.card ι + 1) * L) 1 (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 q hq
  refine ⟨max ϱ₂ (max (2 * Fintype.card ι * ((L : ℝ) + 2) + 3)
      (max (4 * Fintype.card ι * L) (max (2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
        (max (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)
          (4 * Fintype.card ι * Real.log L + 1))))),
    min α₁ ε₃, ν₁ + 12 * L + 16 * Fintype.card ι + 16, lt_min hα₁ hε₃,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₂, hϱ3, hϱ4, hϱ5, hϱ6, hϱ7⟩ := hϱ
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK
    (by omega)
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hrows := (H7q N K k Ω hgeom hkK (by omega) ϱ hϱ₂ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb).2.1
  have hε0 : 0 ≤ min α₁ ε₃ := (lt_min hα₁ hε₃).le
  obtain ⟨T, hT, -⟩ := exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) hgeom (by linarith) hϱ4 hϱ5 hsep
    (fun l ↦ 𝒜 (W l)) (mul_nonneg hcb hε0)
    (norm_plaquetteHolonomy_adjointColour_comp_sub_one_le b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb hW) hV.2.2.2 0 Qb zero_le_one
    (2 * (Fintype.card ι + 1) * L) hϱ6 one_pos (by linarith) hq.le hrows rfl rfl
    (Hδ _ hε0 (min_le_right _ _))
  exact ⟨T, hT⟩

/-- Said first: as `exists_gaugeComplementHessian_premises_of_plaquette` (the print's operators on
a domain `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417, here all links of
the torus; the print's averages read as the carrier's; the plaquettes only, in the place of
(3.35); `L ≥ 3`), with its volume hypotheses replaced by `N ≥ ν₀`.

**The five premises of the closed form of the print's `G` hold together at small plaquettes**:
for `L ≥ 3` and `a > 0` there are `ϱ₀`, `ε₁ > 0` and `ν₀`, bound after `b`, `τ`, `L`, `a` and
before `N`, `K`, `k`, `Ω`, `ϱ`, `W` and `Qb`, such that on every multiscale geometry of depth
`k ≤ K` of the tower torus with `N ≥ ν₀`, separated by `ϱ ≥ ϱ₀`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with `Q'` the cell matrix of the print's kernel of `W` and `Qb` the
print's averages on the bonds of the levels: `G'` and `Q' G'² Q'*` are invertible, `Qb (D v) = 0`
whenever `Q' v = 0` (the kernel form of (3.115), p. 418), and `T = Δ_a = H + D R Dᴴ + Qbᴴ Wb Qb`
((3.111), p. 417; `Wb` the diagonal of the weights `a (L^j)^{-(d+4)}`) is positive definite with
`Qb T⁻¹ Qbᴴ` invertible: the premises `hB`, `hK`, `hQD`, `hT` and `hS` of
`posDef_gaugeComplementHessian_add`, `inv_gaugeComplementHessian_add_eq` and
`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq` (`hsupp` is
`cellKernelMatrix_apply_ne_zero`). Proof: `exists_gaugeComplementHessian_premises_of_plaquette`
for the first four; for `hS`, the right inverse of `Qb`
(`exists_towerLevelLineSum_mul_eq_one_of_plaquette`) makes `v ↦ v Qb` injective
(`Matrix.injective_vecMul_of_mul_eq_one` on the columns of all links), so `Qb T⁻¹ Qbᴴ` is
invertible (`Matrix.PosDef.isUnit_det_mul_inv_mul_conjTranspose`). -/
theorem exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) *ᵥ v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        T = torusHessianMatrix b τᵣ W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
        T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  obtain ⟨ϱR, εR, hεR, HR⟩ := exists_gaugeComplementHessian_premises_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱS, εS, νS, hεS, HS⟩ := exists_towerLevelLineSum_mul_eq_one_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL
  refine ⟨max ϱR ϱS, min εR εS, νS + 12 * L + 16 * Fintype.card ι + 16, lt_min hεR hεS,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK
    (by omega)
  have Hc := HR N K hV.1 hV.2.1 k Ω hkK hgeom hV.2.2.1 ϱ ((le_max_left _ _).trans hϱ) hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) Qb hQb
  obtain ⟨Tr, hTr⟩ := HS N K (by omega) k Ω hkK hgeom ϱ ((le_max_right _ _).trans hϱ) hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  have hinj0 := Matrix.injective_vecMul_of_mul_eq_one hTr
  have hinj : Function.Injective Qb.vecMul := fun x y hxy ↦ hinj0 (funext fun j ↦ by
    simpa only [vecMul, dotProduct, submatrix_apply, id] using congrFun hxy j.1)
  refine ⟨Hc.1, Hc.2.1, Hc.2.2.1, fun T hT ↦ ?_⟩
  subst hT
  exact ⟨Hc.2.2.2, Hc.2.2.2.isUnit_det_mul_inv_mul_conjTranspose hinj⟩

/-- Said first: as `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` (the print's
operators on a domain `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417,
here all links of the torus; the print's averages read as the carrier's; the plaquettes only, in
the place of (3.35); `L ≥ 3`); the print's route to its estimates of `G` is the series (3.130),
here the exact closed forms.

**The pulled form, its inverse and its coarse form at every background with small plaquettes,
every premise discharged**: for `L ≥ 3` and `a > 0` there are `ϱ₀`, `ε₁ > 0` and `ν₀`, bound after
`b`, `τ`, `L`, `a` and before `N`, `K`, `k`, `Ω`, `ϱ`, `W`, such that on every multiscale geometry
of depth `k ≤ K` of the tower torus with `N ≥ ν₀`, separated by `ϱ ≥ ϱ₀`, at every background `W`
with `‖W(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²`, with `Qb` the print's averages on the bonds of the levels, `Wb`
the diagonal of the weights `a (L^j)^{-(d+4)}`, `Q'` the cell matrix of the print's kernel of `W`,
`D` the covariant differences at `Ad W`, `R` the Landau projection, `P = D G' R`, `Δ` the Hessian
matrix and `T = Δ + D R Dᴴ + Qbᴴ Wb Qb` (`Δ_a`, (3.111), p. 417):
(1) `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` is positive definite (below (3.122), p. 420);
(2) some `N₀` has `(R - Θ₀) N₀ = R`, and for every such `N₀`
`G = T⁻¹ - (P - T⁻¹ (Δ P)) N₀ (Pᴴ - (Δ P)ᴴ T⁻¹) + P Pᴴ` (`G₀ = T⁻¹`, p. 421);
(3) some `N` has `(R - Θ) N = R`, and for every such `N`
`(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹ + Hᴴ (Δ P) N (Δ P)ᴴ H`, `H = constrainedMinimizer T⁻¹ Qb` (the
coarse form of (3.126), p. 420, through `G₀`).
These are `posDef_gaugeComplementHessian_add`, `inv_gaugeComplementHessian_add_eq` and
`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq` (the Landau pullback of
`Matrix.inv_mul_inv_mul_conjTranspose_eq_add_of_wardDefect` at `A = P`, `B = R Dᴴ`, with
`B A = R` and `Qb A = 0`) with every premise from
`exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` and `hsupp` from
`cellKernelMatrix_apply_ne_zero`. -/
theorem exists_pullbackGauge_coarse_eq_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb).PosDef ∧
      ((∃ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ) ∧
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ =
          T⁻¹ - (P - T⁻¹ * (torusHessianMatrix b τᵣ W * P)) * N₀ *
            (Pᴴ - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹) + P * Pᴴ) ∧
      (∃ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ) ∧
      ∀ N₁ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Matrix.constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
            (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ →
        (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ =
          (Qb * T⁻¹ * Qbᴴ)⁻¹ + (Matrix.constrainedMinimizer T⁻¹ Qb)ᴴ *
            (torusHessianMatrix b τᵣ W * P) * N₁ * (torusHessianMatrix b τᵣ W * P)ᴴ *
              Matrix.constrainedMinimizer T⁻¹ Qb := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ P hP T hT ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  subst hWb hQ' hD hRℓ hP
  obtain ⟨hTd, hS⟩ := HT T hT
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  exact ⟨posDef_gaugeComplementHessian_add L k Ω b τ htr hb W _ a hgeom hsupp hB hK hQD
      (by rw [← hT]; exact hTd),
    inv_gaugeComplementHessian_add_eq L k Ω b τ htr hb W _ a hgeom hsupp hB hK hQD hT hTd,
    inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq L k Ω b τ htr hb W _ a hgeom
      hsupp hB hK hQD hT hTd hS⟩

/-- Said first: a REDUCTION of the hypotheses on the part `E` of the class of rows (Hermitian, and
the sup form of `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows` and
`IsUniformAveragingFrame.exists_pointwise_inv_add_le_of_rows`) at `E = Δ' - Ξ` to the bound of the
multiplier of `Ξ`, which is a premise: in the print the multiplier is `(L^jη)^{d+1} (H*J)(b)` of
(3.136) (T. Bałaban, CMP 99 (1985), 389), bounded there from (3.36) and (3.133); `Δ' = H - ½ Cᴴ C`
is `hessianCurlDefect` ((3.10), p. 392); all links of the torus stand in the place of a domain with
Dirichlet conditions (p. 417) and the plaquette bound in the place of (3.35); `L ≥ 3`.

**`Δ' - Ξ` is Hermitian and has the sup form at small plaquettes**: for `L ≥ 3` there are
`c_H, C_Ξ ≥ 0`, `α₁ > 0`, `ϱ₂` and `ν₁`, depending on `d`, `L` and the colour algebra with `b`,
`τ`, bound before the volume, the depth, the geometry, the separation, the background and the
multiplier, such that on every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`,
`N ≥ ν₁`, separated at `ϱ ≥ ϱ₂`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ α₁`, and for every real multiplier `φ` with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}`, the
matrix `Δ' - Ξ` (`Ξ` the matrix of the second jets at `0` of the rows weighted by `φ`, the print's
`Δ^{(2)}` of (3.134), (3.136), at the carrier's real coordinate `towerNewCoord`) is Hermitian and
`‖((Δ' - Ξ) v)(x)‖ ≤ (c_H ε + C_Ξ B_φ) ℓ(x)⁻² sup_{dist(x', x) ≤ R ℓ(x)} ‖v(x')‖`,
`R = 2 (d + 1) L`. Proof: `isHermitian_hessianCurlDefect` and
`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette` (radius `R`, separation
`ϱ ≥ 4 L`) for `Δ'`; conclusions (5) and (6) of `exists_towerLevelLineSum_rows_of_plaquette` for
`Ξ`. -/
theorem exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ cH CΞ : ℝ, 0 ≤ cH ∧ 0 ≤ CΞ ∧ ∃ α₁ ϱ₂ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ α₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
      (hessianCurlDefect b τ htr hb W - Ξ).IsHermitian ∧
      ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField ((hessianCurlDefect b τ htr hb W - Ξ) *ᵥ v) x‖ ≤
          (cH * ε + CΞ * Bφ) / layerScale L k Ω x.1 ^ 2 *
            ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
                ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
              ‖euclideanField v b'.1‖ := by
  obtain ⟨_KQ, CΞ, -, hCΞ, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H7q⟩ := H7 1 one_pos
  have hR2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  refine ⟨4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))), CΞ, by positivity, hCΞ, α₁, max ϱ₂ (4 * L), ν₁, hα₁,
    fun N K _ k Ω hgeom hkK hν ϱ hϱ hsep W ε hε0 hεα hW φm Bφ hBφ hφ hφr Ξ hΞ ↦ ?_⟩
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hν ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 _ rfl
  subst hΞ
  refine ⟨(isHermitian_hessianCurlDefect b τ htr hb W).sub (Hc.2.2.2.2.2 φm hφr), fun v x ↦ ?_⟩
  have h1 := norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
    (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hε0 (by omega) hgeom.nested hsep
    ((le_max_right _ _).trans hϱ) (by exact_mod_cast hR2) hW v x
  have h2 := Hc.2.2.2.2.1 φm Bφ hBφ hφ v x
  rw [sub_mulVec]
  have e : ∀ u u' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      euclideanField (u - u') x = euclideanField u x - euclideanField u' x := fun u u' ↦ by
    ext i
    rfl
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS. The colour algebra is that of the complex `2 × 2` matrices (the `L²`
operator norm, the matrix order), `b` orthonormal for the real part of a positive tracial `τ` (an
instance: `Matrix.hermitianBasis` and `Matrix.tracePositiveLinearMap`, by
`reCLM_comp_tracePositiveLinearMap_hermitianBasis_mul`); the tower has depth `K = k`, for every
`k`; every domain of the geometry is the whole torus; `a = 1`; the averages are the print's at
the contour family (T. Bałaban, CMP 99 (1985), 389, (3.15), read as the carrier's); all links of
the torus in the place of a domain with Dirichlet conditions (p. 417).

**The premises of the coarse form of the print's `G` hold together at a curved background, `hS`
included**: for `L ≥ 3`, directions `μ₀ < ν₀` and every depth `k` there are a base `N + 1` and a
background `W` of `2 × 2` unitaries, constant along each direction, such that in the same example:
the plaquette of `W` in the plane `(μ₀, ν₀)` is not `1` at any site; the geometry is a multiscale
geometry; `Q'` reads each cell on its sites (`hsupp`); `G'` and `Q' G'² Q'*` are invertible
(`hB`, `hK`); `Qb (D v) = 0` whenever `Q' v = 0` (`hQD`); `T = Δ_a` is positive definite (`hT`);
`Qb T⁻¹ Qbᴴ` is invertible (`hS`): every premise of
`inv_mul_inv_gaugeComplementHessian_add_mul_conjTranspose_eq` at `Wb` the diagonal of the
weights. From `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette` at `N = ν₀` and the
field of `exists_const_plaquetteHolonomy_le_and_ne` at `η = ε₁ L^{-2k}` (`layer_const_univ`).

Exercises: (i) premise satisfiability of the reduction, jointly, at one background, with every
regime-dependent premise (`hB`, `hK`, `hQD`, `hT`, `hS`) compiled as an implication of the
plaquette bound and of `N ≥ ν₀`; (iii) non-degeneracy: the background is curved at every site of
the plane `(μ₀, ν₀)`, stated in the same example. Not (ii). NOT shown: that the averages at `W`
differ from the averages at the trivial field (the depth-one witness
`gaugeComplementHessian_premises_witness` reaches `hS` through that equality; this one does not
use it); `R ≠ 0` or `Θ₀ ≠ 0` at this background. -/
theorem gaugeComplementHessian_premises_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (k : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Q' := cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → _)
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * multiscaleLandauProjection univ L k Ω
          (fun l ↦ 𝒜 (W l)) Q' 1 * Dᴴ +
        Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ)) * Qb
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      IsMultiscaleGeometry L k Ω ∧ (∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1) ∧
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1) ∧
      (∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Qb *ᵥ (D *ᵥ v) = 0) ∧
      T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL one_pos
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + 1) k)) (Pi.single · 1) hμν
    (η := ε₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hε₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + 1, towerSize_eq k⟩
  have Hc := H (ν₀ + 1) k (Nat.le_succ ν₀) k (fun _ ↦ univ) le_rfl hgeom ϱ₀ le_rfl
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) W (fun p ↦ by rw [hls]; exact h1 p) _ rfl
  refine ⟨ν₀, W, ?_⟩
  intro Ω Q' D Qb T
  obtain ⟨hT, hS⟩ := Hc.2.2.2 T rfl
  exact ⟨h3, hgeom, fun c y h ↦ cellKernelMatrix_apply_ne_zero h, Hc.1, Hc.2.1, Hc.2.2.1, hT,
    hS⟩

/-- Said first: a WITNESS, with the data of `gaugeComplementHessian_premises_curved_witness`
(the `2 × 2` matrices, depth `K = k` for every `k`, every domain the whole torus, `a = 1`, the
print's averages at the contour family read as the carrier's, T. Bałaban, CMP 99 (1985), 389,
(3.15)).

**The coarse form of the print's `G` holds at a curved background**: for `L ≥ 3`, directions
`μ₀ < ν₀` and every depth `k` there are a base `N + 1` and a background `W` of `2 × 2` unitaries
whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, such that in the same example the
pulled form `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb` is positive definite and some `N₁` with
`(R - Θ) N₁ = R` gives `(Qb G Qbᴴ)⁻¹ = (Qb T⁻¹ Qbᴴ)⁻¹ + Hᴴ (Δ P) N₁ (Δ P)ᴴ H`
(`exists_pullbackGauge_coarse_eq_of_plaquette` at `N = ν₀` and the field of
`exists_const_plaquetteHolonomy_le_and_ne`).

Exercises: (i) the regime of `exists_pullbackGauge_coarse_eq_of_plaquette` holds at one curved
background, and its conclusion is instantiated there; (iii) non-degeneracy: the curvature is
stated in the same example. Not (ii). NOT shown: `Δ P ≠ 0` (a nonzero correction of the coarse
form) at this background; the matrix layer's witness with a nonzero correction is
`Matrix.PosDef.inv_pullbackGaugeForm_eq_of_landau_witness`. -/
theorem pullbackGauge_coarse_eq_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) (k : ℕ) :
    ∃ (N : ℕ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) k)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) k)) := fun _ ↦ univ
      let Q' := cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) k contourFamily k Ω W c z 𝒜)
      let D := (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} → _)
      let Rℓ := multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1
      let P := D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' 1)⁻¹ * Rℓ
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) k))) L k Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) k)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (k - r.1.1.1.1))
              (⟨towerIndex L (N + 1) k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb := diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 1 : ℝ) : ℂ))
      let T := torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb
      let Hm := Matrix.constrainedMinimizer T⁻¹ Qb
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (gaugeComplementHessian L k Ω b τ htr hb W Q' 1 + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb).PosDef ∧
      ∃ N₁ : Matrix {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))}
          {x : (ι → ZMod (towerSize L (N + 1) k)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) k)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          ((1 - Hm * Qb) * T⁻¹) * (torusHessianMatrix b τᵣ W * P))) * N₁ = Rℓ ∧
        (Qb * (gaugeComplementHessian L k Ω b τ htr hb W Q' 1 + D * Rℓ * Dᴴ +
            Qbᴴ * Wb * Qb)⁻¹ * Qbᴴ)⁻¹ =
          (Qb * T⁻¹ * Qbᴴ)⁻¹ + Hmᴴ * (torusHessianMatrix b τᵣ W * P) * N₁ *
            (torusHessianMatrix b τᵣ W * P)ᴴ * Hm := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_pullbackGauge_coarse_eq_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL one_pos
  have hls : ∀ x, layerScale L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) x = (L : ℝ) ^ k :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (ν₀ + 1) k)) (Pi.single · 1) hμν
    (η := ε₁ / ((L : ℝ) ^ k) ^ 2)
    (div_pos hε₁ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  have hgeom : IsMultiscaleGeometry L k
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₀ + 1) k)))) :=
    isMultiscaleGeometry_const_univ (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
      ⟨ν₀ + 1, towerSize_eq k⟩
  have Hc := H (ν₀ + 1) k (Nat.le_succ ν₀) k (fun _ ↦ univ) le_rfl hgeom ϱ₀ le_rfl
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) W (fun p ↦ by rw [hls]; exact h1 p) _ rfl _ rfl
    _ rfl _ rfl _ rfl _ rfl _ rfl
  refine ⟨ν₀, W, ?_⟩
  intro Ω Q' D Rℓ P Qb Wb T Hm
  obtain ⟨N₁, hN₁⟩ := Hc.2.2.1
  exact ⟨h3, Hc.1, N₁, hN₁, Hc.2.2.2 N₁ hN₁⟩

/-- Said first: a WITNESS, at the colour algebra of the complex `2 × 2` matrices with `b`, `τ` as
in `gaugeComplementHessian_premises_curved_witness`; depth `K = k = 1`; the data of
`towerLevelLineSum_rows_of_plaquette_witness`.

**The hypotheses of `exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette` hold
together at a curved background, with a nonzero real multiplier**: for `L ≥ 3`, directions
`μ₀ < ν₀` and every `B_φ > 0` there are a base `N + 1`, a geometry `Ω` whose domains are the whole
torus, a background `W` of `2 × 2` unitaries whose plaquette in the plane `(μ₀, ν₀)` is not `1` at
any site, and a real multiplier `φ` with `‖φ_c‖ ≤ B_φ L^{d j(c)} / L^{4 j(c)}` that vanishes
nowhere, such that `Δ' - Ξ` is Hermitian and has the sup form at the radius `2 (d + 1) L` with
some constant `e ≥ 0`. The theorem's constants are taken from it: `ε = α₁`, `N = ν₁`, `ϱ = ϱ₂`.

Exercises: (i) premise satisfiability of the reduction, jointly, at one curved background with a
nonzero multiplier; (iii) non-degeneracy: the curvature and the nonvanishing of the multiplier are
stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0` at this background. -/
theorem hessianCurlDefect_sub_supForm_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {Bφ : ℝ} (hBφ : 0 < Bφ) :
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ (∀ c i, φm c i ≠ 0) ∧
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧ (∀ c i, star (φm c i) = φm c i) ∧
      (let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      (hessianCurlDefect b τ htr hb W - Ξ).IsHermitian ∧ ∃ e : ℝ, 0 ≤ e ∧
        ∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
          ‖euclideanField ((hessianCurlDefect b τ htr hb W - Ξ) *ᵥ v) x‖ ≤
            e / layerScale L 1 Ω x.1 ^ 2 *
              ⨆ b' : {b' : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
                (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                  b'.1 x.1 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L 1 Ω x.1},
                ‖euclideanField v b'.1‖) := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, H⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  obtain ⟨Ω, W, φm, hgeom, hsep, -, -, hW, hφ, hφr, hcurv, -, hφ0⟩ :=
    towerLevelLineSum_rows_of_plaquette_witness (κ := κ) (L := L) hμν ν₁ hα₁ hBφ
  have Hc := H (ν₁ + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ ν₁) ϱ₂ le_rfl (hsep ϱ₂) W α₁ hα₁.le
    le_rfl hW φm Bφ hBφ.le hφ hφr _ rfl
  refine ⟨ν₁, Ω, W, φm, hcurv, hφ0, hφ, hφr, ?_⟩
  intro Ξ
  exact ⟨Hc.1, cH * α₁ + CΞ * Bφ,
    add_nonneg (mul_nonneg hcH hα₁.le) (mul_nonneg hCΞ hBφ.le), Hc.2⟩

end Witness

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.le_towerSize_of_twelve_mul_add_le'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_towerSize_of_twelve_mul_add_le

/-- info:
'LatticeGauge.Multiscale.exists_pos_rowsRightInverse_smallness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_rowsRightInverse_smallness

/-- info:
'LatticeGauge.Multiscale.exists_towerLevelLineSum_mul_eq_one_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_towerLevelLineSum_mul_eq_one_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_coarse_eq_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pullbackGauge_coarse_eq_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette

/-- info:
'LatticeGauge.Multiscale.gaugeComplementHessian_premises_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeComplementHessian_premises_curved_witness

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_coarse_eq_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_coarse_eq_curved_witness

/-- info:
'LatticeGauge.Multiscale.hessianCurlDefect_sub_supForm_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianCurlDefect_sub_supForm_curved_witness
