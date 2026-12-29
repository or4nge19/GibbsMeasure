/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichletSecondJet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRowsTowerDomain

/-!
# The inverse line covariance of a domain at the print's objects

T. Bałaban, CMP 99 (1985), 389, (3.132), p. 422, on `Ω₀ = S`: the rows are the tower block-sum
averages (0.4) of CMP 109 (1987) on the bonds meeting `S`, the averaging of the cells is the gauge
average of the contour family, and `E = H_P - ½ Cᴴ C - Ξ` with `P` the plaquettes of `S`.

* `sum_le_re_and_re_le_and_blockNorm_le_of_gaugeAverage`: the coercivity, the one-sided bound of
  `E` and the decay of the inverse on `S` from the torus coercivity, the plaquettes of `P`, the
  form of `Ξ` and the decay of `(H_P - Ξ + D R Dᴴ + Qᴴ W Q)↾S⁻¹`;
* `exists_norm_star_dotProduct_towerNewCoordHessian_mulVec_le`: the form of `Ξ` is small,
  uniformly in the multiplier.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

omit [DecidableEq κ] in
/-- The sum over the links of their colour sums is the sum over the coordinates of the links. -/
theorem sum_latticeLink_sum_norm_sq_div_eq {n : ℕ} [NeZero n] (ℓ : (ι → ZMod n) → ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ l : LatticeLink (ι → ZMod n) ι, (∑ i, ‖v ((l.site, l.dir), i)‖ ^ 2) / ℓ l.site ^ 2 =
      ∑ x : ((ι → ZMod n) × ι) × κ, (ℓ x.1.1 ^ 2)⁻¹ * ‖v x‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
  rw [div_eq_inv_mul, Finset.mul_sum]
  rfl

section Domain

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

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W => fun l ↦ 𝒜 (W l)

open scoped Matrix.Norms.L2Operator in
/-- **The premises `h3`, `hEb`, `hdec` of the inverse line covariance of a domain at the print's
objects**: for the tower rows `Q_S` of `S ⊇ Ω₁` and `Q_T` of the torus, the gauge average of the
contour family and `E = H_P - ½ Cᴴ C - Ξ`, a lower bound `C` of the torus operator gives the one
on `S` (`sum_mul_norm_sq_le_re_multiscaleOneFormOperator_on_of_univ`), the plaquettes of `P` and a
form bound `e` of `Ξ` bound the form of `E↾S` by `8 (d - 1) L² κ₁ + e`, and the decay of the
blocks of `(H_P - Ξ + D R Dᴴ + Q_Sᴴ W Q_S)↾S⁻¹` is the one of `(G_S⁻¹ + E↾S)⁻¹`. -/
theorem sum_le_re_and_re_le_and_blockNorm_le_of_gaugeAverage {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod (towerSize L N K))} (hS : Ω 1 ⊆ S)
    (hsepS : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hcell : IsCellAverage L k Ω (𝒰 U) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a γ)
    (hK : ∀ S' : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S' → x ∈ S') →
      IsUnit (cornerGreenSq S' L k Ω (𝒰 U) (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a))
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQS : QS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) {C : ℝ}
    (hT : ∀ w : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2 ≤
        C * RCLike.re (star w ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜))
            QT a +
          (torusHessianMatrixOn b τᵣ P U - ((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix
            Subtype.val Subtype.val) *ᵥ w)))
    {κ₁ ϱ e : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (hΞ : ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, ‖star w ⬝ᵥ (Ξ *ᵥ w)‖ ≤
      e * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∑ i, ‖w ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2)
    {K₀ t : ℝ}
    (hdecS : ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          ((torusHessianMatrixOn b τᵣ P U - Ξ +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U) (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜)) a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            QSᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * QS).submatrix
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))⁻¹ *
          diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z))) :
    (∀ v : BondOn S κ → ℂ, ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜))
            QS a +
        (torusHessianMatrixOn b τᵣ P U - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix
          Subtype.val Subtype.val) *ᵥ v))) ∧
    (∀ v : BondOn S κ → ℂ, RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ P U -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val Subtype.val *ᵥ
        v)) ≤
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ + e) *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2) ∧
    ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
      blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
          (multiscaleOneFormOperator S L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z 𝒜))
                QS a +
            (torusHessianMatrixOn b τᵣ P U - ((1 / 2 : ℝ) : ℂ) •
              ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix
              Subtype.val Subtype.val)⁻¹ *
          diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        K₀ * Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  refine ⟨fun v ↦ sum_mul_norm_sq_le_re_multiscaleOneFormOperator_on_of_univ b 𝒜 hgeom
      contourFamily U ha hγ hcell hK S hS hsepS QS hQS QT hQT _ hT v,
    fun v ↦ re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le b τ htr hb U P
      hκ₁ hL hΩ hsep hϱ hW Ξ hΞ S v, fun y z hz ↦ ?_⟩
  rw [multiscaleOneFormOperator_add_submatrix_sub_half_curl_sub_eq]
  exact hdecS y z hz

omit [DecidableEq κ] [PartialOrder A] [StarOrderedRing A] in
/-- **The form of the second jets of the rows is small, uniformly in the multiplier**: with the
hypotheses of `exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near` and a real
multiplier, `|⟨w, Ξ w⟩| ≤ L √#κ C_Ξ B_φ ∑_l ℓ(l)⁻² ∑_c |w(l, c)|²` on all links of the torus: the
sup form of `Ξ` at the radius `2 (d + 1) L ℓ`, with `Ξ` Hermitian
(`exists_isHermitian_towerNewCoordHessian_of_near`). -/
theorem exists_norm_star_dotProduct_towerNewCoordHessian_mulVec_le [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ CΞ ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ}, k ≤ K → ∀ {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → 2 * ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ →
      2 * (2 * ((Fintype.card ι : ℝ) + 1) * L) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ {rP : ℝ}, (Fintype.card ι : ℝ) + 2 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ (φm : LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ)
        (Bφ : ℝ), 0 ≤ Bφ →
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ‖star w ⬝ᵥ ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) *ᵥ w)‖ ≤
          L * √(Fintype.card κ) * (CΞ * Bφ) * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (∑ i, ‖w ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2 := by
  obtain ⟨α₅, hα₅, CΞ, hCΞ, ν₅, H5⟩ :=
    exists_norm_euclideanField_towerNewCoordHessian_mulVec_le_of_near (ι := ι) b hL
  obtain ⟨α₆, hα₆, ν₆, H6⟩ := exists_isHermitian_towerNewCoordHessian_of_near (ι := ι) b hL
  refine ⟨min α₅ α₆, lt_min hα₅ hα₆, CΞ, hCΞ, max ν₅ ν₆, fun N K _ hN k hkK Ω ϱ hΩ hϱ hϱ' hsep W
    α hα hαα rP hrP hU φm Bφ hBφ hφ hreal w ↦ ?_⟩
  have hL1 : 1 ≤ L := by omega
  have h6 : ((Fintype.card ι : ℝ) + 2) * L ≤ ϱ := by
    have : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 2) * L := by positivity
    linarith
  have hH := H6 N K ((le_max_right _ _).trans hN) hkK hΩ h6 hsep W α hα
    (hαα.trans (min_le_right _ _)) hrP hU φm hreal
  have hsup := fun v x ↦ H5 N K ((le_max_left _ _).trans hN) hkK hΩ hϱ hsep W α hα
    (hαα.trans (min_le_left _ _)) hrP hU φm Bφ hBφ hφ v x
  have h := norm_star_dotProduct_mulVec_le_of_norm_euclideanField_mulVec_le_iSup
    (R := 2 * ((Fintype.card ι : ℝ) + 1) * L) hL1 hΩ hsep (by positivity) hϱ'
    (mul_nonneg hCΞ hBφ) _ hH hsup w
  rw [← sum_latticeLink_sum_norm_sq_div_eq (layerScale L k Ω) w] at h
  exact h

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sum_le_re_and_re_le_and_blockNorm_le_of_gaugeAverage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_le_re_and_re_le_and_blockNorm_le_of_gaugeAverage

/-- info:
'LatticeGauge.Multiscale.sum_latticeLink_sum_norm_sq_div_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_latticeLink_sum_norm_sq_div_eq

/-- info:
'LatticeGauge.Multiscale.exists_norm_star_dotProduct_towerNewCoordHessian_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_star_dotProduct_towerNewCoordHessian_mulVec_le
