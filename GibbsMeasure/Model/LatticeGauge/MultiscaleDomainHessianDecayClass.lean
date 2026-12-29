/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainMassRowsClass

/-!
# The torus operator of a domain for rows in the class

T. Bałaban, CMP 99 (1985), 389: the bounds behind (3.46) of `G = (Δ_a↾Ω₀)⁻¹` (p. 398) under (3.35)
on `Ω₀` only (p. 396), for every matrix of averages of the `1`-forms in `IsLevelBondRowsOn S` in
place of the print's averages: the operator of `S` is a compression of a torus operator at the
torus rows equal to the rows of `S` on the bonds meeting `S` and to the covariant line sums
elsewhere; that operator is coercive and its mass part has a bounded block Schur norm.

* `sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add_of_lower`: a lower bound of
  `T(Qm) + E` gives one of `T(Q) + E` for nearby rows, `E` bounded below with the curl energy;
* `neg_le_half_sum_norm_curl_sq_add_re_torusHessianMatrixOn_sub`: that lower bound for
  `E = H_P - ½ Cᴴ C` from the plaquettes of `P`;
* `multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ_of_eq_dite`,
  `torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite`: the compressions;
* `exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows`: the mass part;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows`: the coercivity, by
  comparison with the print's averages.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- **The operator of `S` for rows on `S` is a compression of the torus operator**: the conclusion
of `multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ'` for any rows `Q` on the bonds of
the levels of `S` and the torus rows `QT` equal to `Q` on the bonds meeting `S` and to the
covariant line sums on the others. -/
theorem multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ_of_eq_dite {A : Type*}
    [CStarAlgebra A] (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (fun l ↦ ρ (U l))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a γ)
    (hK : ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a))
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (o : List ι)
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
        QS (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (U l)) r p)
    (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) :
    multiscaleOneFormOperator S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
        QS a + E.submatrix Subtype.val Subtype.val =
      (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
        QT a + E.submatrix Subtype.val Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
  have hBS := isUnit_multiscaleOperatorOn hgeom ha hγ hQ S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha hγ hQ univ
  have hKS := hK S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx
  have hKT := hK univ fun x _ ↦ mem_univ x
  have hcomp := multiscaleOneFormOperator_eq_submatrix_univ_of_supp
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
    hgeom hS hsep (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦
      cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ ρ (U l)) hBS hBT hKS hKT QS QT (eq_submatrix_of_eq_dite o _ QS QT hQT)
    (fun r hr p ↦ apply_eq_zero_of_not_isLevelBond_of_eq_dite hgeom hS o _ QS QT hQT r hr p)
  rw [hcomp, submatrix_add]
  rfl

section Compare

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **A lower bound of the model operator plus a part `E` gives one for nearby rows**, `E` not
small: if `∑ ℓ⁻² ‖v‖² ≤ K₀ Re ⟨v, (T(Qm) + E) v⟩` for every `v` (`K₀ > 0`), the defect of the rows
has `a ∑ m^{-(d+4)} ‖((Q - W Qm) w)‖² ≤ β ∑ ℓ⁻² ‖w‖²` for a matrix `W` preserving the weighted norm,
`½ ‖C w‖² + Re ⟨w, E w⟩ ≥ -e ∑ ℓ⁻² ‖w‖²` and `K₀ (e + 2 β) ≤ 1/2`, then
`∑ ℓ⁻² ‖v‖² ≤ 4 K₀ Re ⟨v, (T(Q) + E) v⟩`: both forms are `½ ‖C w‖² + ‖R Dᴴ w‖² + Re ⟨w, E w⟩`
plus the averaging energies, and `∑ w ‖Qm w‖² ≤ 2 ∑ w ‖Q w‖² + 2 ∑ w ‖(Q - W Qm) w‖²`. -/
theorem sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add_of_lower
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q Qm : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hWω : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {K₀ β e : ℝ} (hK₀ : 0 < K₀) (hβe : K₀ * (e + 2 * β) ≤ 1 / 2)
    (E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hmodel : ∀ v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Qm a +
          E.submatrix Subtype.val Subtype.val) *ᵥ v)))
    (hdef : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖((Q - W * Qm) *ᵥ w) q‖ ^ 2 ≤
        β * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2)
    (hlow : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      -(e * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2) ≤
        1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ w) p‖ ^ 2 +
          RCLike.re (star w ⬝ᵥ (E *ᵥ w)))
    (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      4 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' Q a +
        E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ,
      w = fun p ↦ v ⟨p, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hv : v = fun i ↦ w i.1 := by
    rw [hw]
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hS : ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 =
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
    rw [hv]
    exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
  have hEv : RCLike.re (star v ⬝ᵥ (E.submatrix Subtype.val Subtype.val *ᵥ v)) =
      RCLike.re (star w ⬝ᵥ (E *ᵥ w)) := by
    rw [hv, star_dotProduct_submatrix_mulVec Subtype.val_injective, extend_val_bondOn_univ]
  have hsplit : ∀ X : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ,
      RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω U Q' X a +
        E.submatrix Subtype.val Subtype.val) *ᵥ v)) =
      RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' X a *ᵥ v)) +
        RCLike.re (star w ⬝ᵥ (E *ᵥ w)) := fun X ↦ by
    rw [add_mulVec, dotProduct_add, map_add, hEv]
  have hw' : ∀ X : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ,
      ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(X *ᵥ w) r‖ ^ 2 =
        a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(X *ᵥ w) q‖ ^ 2 :=
    fun X ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [levelBondWeight, div_eq_mul_inv, mul_assoc]
  have hTQ := re_star_dotProduct_multiscaleOneFormOperator_univ_eq U Q' Q a w
  have hTm := re_star_dotProduct_multiscaleOneFormOperator_univ_eq U Q' Qm a w
  rw [← hv, hw' Q] at hTQ
  rw [← hv, hw' Qm] at hTm
  have hWv : W *ᵥ (Qm *ᵥ w) = Q *ᵥ w + -((Q - W * Qm) *ᵥ w) := by
    rw [sub_mulVec, ← mulVec_mulVec]
    abel
  have h2 := Matrix.sum_mul_norm_add_sq_le
    (w := fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹)
    (fun q ↦ inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
    (Q *ᵥ w) (-((Q - W * Qm) *ᵥ w))
  rw [← hWv, hWω] at h2
  simp only [Pi.neg_apply, norm_neg] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  have hB0 : 0 ≤ ∑ x, ‖(multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ w)) x‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS0 : 0 ≤ ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 :=
    sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
  have h1 := hmodel v
  have hd := hdef w
  have hl := hlow w
  rw [hS, hsplit Qm, hTm] at h1
  rw [hS, hsplit Q, hTQ]
  have hY : 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ w) p‖ ^ 2 +
        ∑ x, ‖(multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ w)) x‖ ^ 2 +
        a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(Qm *ᵥ w) q‖ ^ 2 +
        RCLike.re (star w ⬝ᵥ (E *ᵥ w)) ≤
      2 * (1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ w) p‖ ^ 2 +
        ∑ x, ‖(multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ w)) x‖ ^ 2 +
        a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(Q *ᵥ w) q‖ ^ 2 +
        RCLike.re (star w ⬝ᵥ (E *ᵥ w))) +
      (e + 2 * β) * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
    linarith only [h3, hd, hl, hB0]
  have p1 := mul_le_mul_of_nonneg_left hY hK₀.le
  have p3 := mul_le_mul_of_nonneg_right hβe hS0
  linarith only [h1, p1, p3]

end Compare

section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **Half the curl energy plus the form of `H_P - ½ Cᴴ C` is bounded below from the plaquettes of
`P`**: under the hypotheses of `norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq`, for
every complex `w`, `½ ‖C w‖² + Re ⟨w, (H_P - ½ Cᴴ C) w⟩ ≥ -8 (d - 1) L² κ₁ ∑ ℓ⁻² ‖w‖²`: the left
side is `½ ‖C_P w‖² + Re ⟨w, Δ'_P w⟩`. -/
theorem neg_le_half_sum_norm_curl_sq_add_re_torusHessianMatrixOn_sub {n : ℕ} [NeZero n]
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) :
    -(8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2) ≤
      1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (𝒰 W) *ᵥ w) p‖ ^ 2 +
        RCLike.re (star w ⬝ᵥ ((torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ w)) := by
  have hq : ∀ C : Matrix (((ι → ZMod n) × (ι × ι)) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      RCLike.re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ w)) =
        1 / 2 * ∑ p, ‖(C *ᵥ w) p‖ ^ 2 := fun C ↦ by
    have hn : star (C *ᵥ w) ⬝ᵥ (C *ᵥ w) = ((∑ p, ‖(C *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hn,
      smul_eq_mul, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have hD : |RCLike.re (star w ⬝ᵥ (hessianCurlDefectOn b τ htr hb W P *ᵥ w))| ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
    refine (RCLike.abs_re_le_norm _).trans
      ((norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq b τ htr hb W L k Ω P hκ₁
        hL hΩ hsep hϱ hW w).trans (le_of_eq ?_))
    congr 1
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ ?_
    rw [div_eq_inv_mul, Finset.mul_sum]
    rfl
  have e1 : RCLike.re (star w ⬝ᵥ ((torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ w)) =
      RCLike.re (star w ⬝ᵥ (hessianCurlDefectOn b τ htr hb W P *ᵥ w)) +
        1 / 2 * ∑ p, ‖(covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) *ᵥ w) p‖ ^ 2 -
        1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (𝒰 W) *ᵥ w) p‖ ^ 2 := by
    rw [hessianCurlDefectOn, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, map_sub,
      map_sub, hq, hq]
    ring
  have hCP : 0 ≤ ∑ p, ‖(covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) *ᵥ w) p‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [e1]
  linarith only [(abs_le.1 hD).1, hCP]

open scoped Matrix.Norms.L2Operator in
/-- **The operator of a domain minus `Ξ` is a compression of a torus operator, for rows on `S`**:
the conclusion of `torusHessianMatrixOn_sub_add_eq_submatrix_univ` for any rows `Q` on the bonds of
the levels of `S` and the torus rows `QT` equal to `Q` on the bonds meeting `S` and to the
covariant line sums on the others. -/
theorem torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite {L N K k : ℕ} [NeZero L]
    [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hQ' : IsCellAverage L k Ω (𝒰 U)
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
        (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a γ)
    (hK : ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      IsUnit (cornerGreenSq S L k Ω (𝒰 U)
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
          (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a))
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (o : List ι)
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of fun r p ↦
      if h : r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S then
        Q (⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, h⟩, r.2) p
      else levelLineSumMatrix univ o L k Ω (𝒰 U) r p)
    (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) :
    (torusHessianMatrixOn b τᵣ P U - Ξ +
      (torusDiffMatrix (𝒰 U)).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
        multiscaleLandauProjection S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a *
        ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
      Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) =
      (multiscaleOneFormOperator univ L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) QT a +
        (torusHessianMatrixOn b τᵣ P U -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val
              Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
  have e1 : (torusHessianMatrixOn b τᵣ
        P U - Ξ +
      (torusDiffMatrix (𝒰 U)).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
        multiscaleLandauProjection S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a *
        ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
      Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
      Subtype.val Subtype.val =
      multiscaleOneFormOperator S L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) Q a +
        (torusHessianMatrixOn b τᵣ
            P U -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 U)) - Ξ).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply, submatrix_apply]
    ring
  rw [e1]
  exact multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ_of_eq_dite
    (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb) hgeom F U ha
    hγ hQ' hK S hS hsep o Q QT hQT _

open scoped Matrix.Norms.L2Operator in
/-- **The mass part of `T + E_P` for rows in the class, from the plaquettes of `S` only**: the
conclusion of `exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem` for every matrix `Q` of
averages on the bonds of the levels of the torus that reads the ball of radius `R L^{j(c)}` and is
within `q` of unitary images of the covariant line sums (the fields `read` and `near` of
`IsLevelBondRowsOn`), with `ν`, `m₀`, `ϱ₀`, `ε₁` chosen after `R` and `q`. -/
theorem exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) (q : ℝ) :
    ∃ ν m₀ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ν ∧ 0 ≤ m₀ ∧ 0 < ε₁ ∧
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ y : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ y) (c, i)) -
              (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (𝒰 U) *ᵥ y) (c, i)))‖ ^
              2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField y x‖ ^ 2) →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
            (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)))) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤ m₀ := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ) hτ hb
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨_γ₀, ε₇, ϱ₇, -, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, -, hcK, hlam, hlamK, -, hεK, HL⟩ :=
    exists_blockSchurNorm_landauProjection_le_of_near (ι := ι) (κ := κ) (MonoidHom.id (unitary A))
      (fun N K F U j x ↦ contourFrame _ L N K F U j x (selfAdjoint.adjointColour b τᵣ hτ hb))
      hC hCad hρ (by omega : 2 ≤ L) ha hγ
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = min lam lamK / 4 := ⟨_, rfl⟩
  have hν : 0 < ν := by rw [hνdef]; exact div_pos (lt_min hlam hlamK) four_pos
  have hνl : 4 * ν ≤ lam := by rw [hνdef]; linarith [min_le_left lam lamK]
  have hνK : 4 * ν ≤ lamK := by rw [hνdef]; linarith [min_le_right lam lamK]
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min ε₆ ε₇) εK := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min (lt_min hε₆ hε₇) hεK
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁7 : ε₁ ≤ ε₇ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁K : ε₁ ≤ εK := by rw [hε₁def]; exact min_le_right _ _
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = 4 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hrP4 : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP := hrPdef.ge
  have hrPd : (Fintype.card ι : ℝ) ≤ rP := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith only [hrP4, hL1, h0]
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have heE : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ +
      16 * Fintype.card ι := add_nonneg (mul_nonneg (by positivity) hε₁.le) (by positivity)
  refine ⟨ν, (√(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) +
      L * √(Fintype.card κ) *
          ((4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ +
              16 * Fintype.card ι) *
            (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι)))) *
        Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν,
    max (max (max ϱ₆ ϱ₇) ϱK) (max (max (2 * ((R : ℝ) + 1) * L) (4 * L)) (max (rP * L + 4)
      (1 + 16 * Fintype.card ι * Real.log L / min lam lamK))), ε₁, 0, hν,
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hcK hκν)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg heE (by positivity))) (Real.exp_pos _).le) hκν), hε₁,
    fun N K _ _ k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hread hnearQ ↦ ?_⟩
  have hϱa := (le_max_left _ _).trans hϱ
  have hϱb := (le_max_right _ _).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱa
  have hϱ7 : ϱ₇ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱa
  have hϱK : ϱK ≤ ϱ := (le_max_right _ _).trans hϱa
  have hϱR : 2 * ((R : ℝ) + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hϱb
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱb
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱb
  have hϱν : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱb
  have hϱ1 : 1 < ϱ := by linarith only [hϱ4, hL1]
  have hϱ3 : (3 : ℝ) < ϱ := by
    have : 0 ≤ rP * L := mul_nonneg (le_trans (Nat.cast_nonneg _) hrPd) (by positivity)
    linarith only [hϱP, this]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hrate := log_div_le_and_le_of_one_add_le (d := Fintype.card ι) Fintype.card_pos
    (L := (L : ℝ)) (by exact_mod_cast (show 1 < L by omega)) hlam hlamK hϱν
  rw [← hνdef] at hrate
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hQc := (H6 N K k Ω hgeom hkK (hsepr hϱ6) o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrP4
    hnear).1
  have hM := (H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U ε₁ hε₁.le hε₁7 rP hrP4 hnear).1
  have hM' : IsAveragingKernel o L k Ω (fun l ↦ selfAdjoint.adjointColour b τᵣ hτ hb
      (MonoidHom.id (unitary A) (U l)))
      (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x (selfAdjoint.adjointColour b τᵣ hτ hb))
      ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 * ε₁) := by
    rw [mul_assoc _ ((L : ℝ) ^ 2) ε₁]
    exact hM
  have hP0 : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (torusDiffMatrix (𝒰 U)).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
          ((torusDiffMatrix (𝒰 U)).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) :=
    HL N K k Ω hgeom ϱ hϱK hsep o ho ho' F U ε₁ hε₁.le hε₁K rP hrPd hnear hM' hQc ν hν hνl hνK
      hrate.1 hrate.2 univ (fun x _ ↦ mem_univ x)
  have hmQ := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep
    (R := R) hϱR hν hrate.2 hν.le (𝒰 U) ha.le Q hread hnearQ
  have hS2 : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ3, hsepS x hx y hy]) (dist_le_torusDist x y)
  have heP := blockSchurNorm_scale_mul_torusHessianMatrixOn_sub_curl_mul_scale_le b τ htr hb U
    hgeom hS2 (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S)
    (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hϱ1 hsep hϱ4 hν
    hrate.2 hU
  exact blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (𝒰 U) _ Q a hmQ hP0 _ heP

open scoped Matrix.Norms.L2Operator in
/-- **The torus operator `T + E_P` is coercive from the plaquettes of `S` only, for rows near the
covariant line sums**: for `L ≥ 3`, `a > 0` and a radius `R` there are `C > 0`, `ϱ₀`, `ε₁ > 0`,
`q₀ > 0` and `ν₀` such that, under the hypotheses of
`exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem`, every matrix `Q` of
averages on the bonds of the levels of the torus within `q`, `|q| ≤ q₀`, of unitary images of the
covariant line sums on the balls of radius `R L^{j(c)}` (the field `near` of `IsLevelBondRowsOn`)
has `∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (T(Q) + E_P) v⟩`: the comparison with the print's averages
(`sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add_of_lower` at the defect of
both rows against the line sums, and the lower bound
`neg_le_half_sum_norm_curl_sq_add_re_torusHessianMatrixOn_sub`). -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) :
    ∃ C ϱ₀ ε₁ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < C ∧ 0 < ε₁ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q : ℝ), |q| ≤ q₀ →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ y : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ y) (c, i)) -
              (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (𝒰 U) *ᵥ y) (c, i)))‖ ^
              2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField y x‖ ^ 2) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              Q a +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U))).submatrix Subtype.val Subtype.val) *ᵥ
              v)) := by
  obtain ⟨C₀, ϱT, εT, hC₀, hεT, HT⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem b τ htr hb (ι := ι)
      (κ := κ) hL ha
  have hκ1 := layerSumConst_nonneg (Fintype.card ι) L 1
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
      Real.exp (1 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
      Real.exp (1 * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hX₀0 : 0 ≤ X₀ := by rw [hX₀]; positivity
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have key : ∀ B t : ℝ, 0 ≤ B → 0 ≤ t → t ≤ 1 / (8 * B + 1) → B * t ≤ 1 / 8 := by
    intro B t hB ht h
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℝ, q₁ = min 1 (1 / (8 * (4 * C₀ * a * X₀) + 1)) := ⟨_, rfl⟩
  have hq₁0 : 0 < q₁ := by
    rw [hq₁]
    exact lt_min one_pos (div_pos one_pos (by positivity))
  have hq₁1 : q₁ ≤ 1 := by rw [hq₁]; exact min_le_left _ _
  have hq₁s : 4 * C₀ * a * X₀ * q₁ ^ 2 ≤ 1 / 8 := by
    have h1 : q₁ ^ 2 ≤ q₁ := by rw [sq]; exact mul_le_of_le_one_left hq₁0.le hq₁1
    have h2 := key (4 * C₀ * a * X₀) q₁ (by positivity) hq₁0.le
      (by rw [hq₁]; exact min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * C₀ * a * X₀)
    linarith only [h2, h3]
  obtain ⟨α₁, ϱ₂, rQ, ν₁, hα₁, HR⟩ := exists_towerLevelLineSum_rows_of_near b τ htr hb (ι := ι)
    (κ := κ) hL hq₁0
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = min 1 (1 / (8 * (4 * C₀ * a * X) + 1)) := ⟨_, rfl⟩
  have hq₀0 : 0 < q₀ := by
    rw [hq₀]
    exact lt_min one_pos (div_pos one_pos (by positivity))
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ,
      ε₁ = min (min εT α₁) (1 / (8 * (8 * C₀ * Fintype.card ι * (L : ℝ) ^ 2) + 1)) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by
    rw [hε₁def]
    exact lt_min (lt_min hεT hα₁) (div_pos one_pos (by positivity))
  have hε₁T : ε₁ ≤ εT := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁α : ε₁ ≤ α₁ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁s : 8 * C₀ * Fintype.card ι * (L : ℝ) ^ 2 * ε₁ ≤ 1 / 8 :=
    key _ ε₁ (by positivity) hε₁.le (by rw [hε₁def]; exact min_le_right _ _)
  refine ⟨4 * C₀, max (max ϱT ϱ₂) (max (2 * ((R : ℝ) + 1) * L)
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (max (rQ * L + 4) (max (1 + 4 * Fintype.card ι * Real.log L) (4 * L))))), ε₁, q₀, ν₁,
    by positivity, hε₁, hq₀0,
    fun N K _ hN hN2 hNν k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q q hq
      hnearQ v ↦ ?_⟩
  have hϱa := (le_max_left _ _).trans hϱ
  have hϱb := (le_max_right _ _).trans hϱ
  have hϱT : ϱT ≤ ϱ := (le_max_left _ _).trans hϱa
  have hϱ2 : ϱ₂ ≤ ϱ := (le_max_right _ _).trans hϱa
  have hϱR : 2 * ((R : ℝ) + 1) * L ≤ ϱ := (le_max_left _ _).trans hϱb
  have hϱR₀ : 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱb
  have hϱP : rQ * L + 4 ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱb
  have hϱc : 1 + 4 * Fintype.card ι * Real.log L ≤ ϱ := ((((le_max_left _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱb
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := ((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱb
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hϱ1 : 1 < ϱ := by linarith only [hϱ4, hL1]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ 1 / 2 * (ϱ - 1) := by linarith only [hϱc]
  -- the model: the print's averages
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω ×
      κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q₀ = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) := ⟨_, rfl⟩
  have hmodel := HT N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱT hsep F hF U S hS hsepS
    (fun p hp ↦ (hU p hp).trans (div_le_div_of_nonneg_right hε₁T (sq_nonneg _))) Q₀ hQ₀
  have hnearα : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rQ * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)).trans
      (div_le_div_of_nonneg_right hε₁α (sq_nonneg _))
  have hR₀ := (HR N K k Ω hgeom hkK hNν ϱ hϱ2 hsep o ho ho' U rQ le_rfl hnearα Q₀ hQ₀).2
  choose V₀ hV₀ using hR₀
  choose V₁ hV₁ using hnearQ
  obtain ⟨W₀, hW₀1, hW₀V, hW₀n⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq V₀
  obtain ⟨W₁, -, hW₁V, hW₁n⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq V₁
  have hW₀' : W₀ᴴ * W₀ = 1 := mul_eq_one_comm.1 hW₀1
  have hωH : ∀ y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      ∑ r, (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W₀ᴴ *ᵥ y) r‖ ^ 2 =
        ∑ r, (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y r‖ ^ 2 := fun y ↦ by
    have h := hW₀n (fun c ↦ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) (W₀ᴴ *ᵥ y)
    rw [mulVec_mulVec, hW₀1, one_mulVec] at h
    exact h.symm
  have hωW : ∀ y : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ,
      ∑ r, (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖((W₁ * W₀ᴴ) *ᵥ y) r‖ ^ 2 =
        ∑ r, (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y r‖ ^ 2 := fun y ↦ by
    rw [← mulVec_mulVec]
    exact (hW₁n (fun c ↦ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) _).trans (hωH y)
  have hdef : ∀ w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      a * ∑ r, (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖((Q - (W₁ * W₀ᴴ) * Q₀) *ᵥ w) r‖ ^ 2 ≤
        (a * (2 * q ^ 2 * X + 2 * q₁ ^ 2 * X₀)) *
          ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := fun w ↦ by
    have d₁ := sum_mul_norm_sub_mul_mulVec_sq_le_of_rows hgeom hϱ1 hsep R hϱR one_pos hcond Q
      (levelLineSumMatrix univ o L k Ω (𝒰 U)) q V₁ hV₁ W₁ hW₁V w
    have d₀ := sum_mul_norm_sub_mul_mulVec_sq_le_of_rows hgeom hϱ1 hsep
      (2 * (Fintype.card ι + 1) * L) hϱR₀ one_pos hcond Q₀
      (levelLineSumMatrix univ o L k Ω (𝒰 U)) q₁ V₀ hV₀ W₀ hW₀V w
    rw [← hX] at d₁
    rw [← hX₀] at d₀
    have hM : Q - (W₁ * W₀ᴴ) * Q₀ = (Q - W₁ * levelLineSumMatrix univ o L k Ω (𝒰 U)) -
        (W₁ * W₀ᴴ) * (Q₀ - W₀ * levelLineSumMatrix univ o L k Ω (𝒰 U)) := by
      rw [Matrix.mul_sub, show (W₁ * W₀ᴴ) * (W₀ * levelLineSumMatrix univ o L k Ω (𝒰 U)) =
        W₁ * levelLineSumMatrix univ o L k Ω (𝒰 U) by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc W₁, hW₀', Matrix.mul_one]]
      abel
    have hsplit : (Q - (W₁ * W₀ᴴ) * Q₀) *ᵥ w =
        (Q - W₁ * levelLineSumMatrix univ o L k Ω (𝒰 U)) *ᵥ w +
          -((W₁ * W₀ᴴ) *ᵥ ((Q₀ - W₀ * levelLineSumMatrix univ o L k Ω (𝒰 U)) *ᵥ w)) := by
      rw [hM, sub_mulVec, ← mulVec_mulVec, sub_eq_add_neg]
    have h2 := Matrix.sum_mul_norm_add_sq_le
      (w := fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹)
      (fun r ↦ inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _))
      ((Q - W₁ * levelLineSumMatrix univ o L k Ω (𝒰 U)) *ᵥ w)
      (-((W₁ * W₀ᴴ) *ᵥ ((Q₀ - W₀ * levelLineSumMatrix univ o L k Ω (𝒰 U)) *ᵥ w)))
    rw [← hsplit] at h2
    simp only [Pi.neg_apply, norm_neg] at h2
    rw [hωW] at h2
    have hS0 : 0 ≤ ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 :=
      sum_nonneg fun p _ ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 ha.le
    have h4 := mul_le_mul_of_nonneg_left d₁ ha.le
    have h5 := mul_le_mul_of_nonneg_left d₀ ha.le
    linarith only [h3, h4, h5]
  have hlow := neg_le_half_sum_norm_curl_sq_add_re_torusHessianMatrixOn_sub b τ htr hb U L k Ω
    (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) hε₁.le (by omega) hgeom.nested hsep hϱ4 hU
  have hq2 : q ^ 2 ≤ q₀ := by
    have hq1 : |q| ≤ 1 := hq.trans (by rw [hq₀]; exact min_le_left _ _)
    calc q ^ 2 = |q| ^ 2 := (sq_abs q).symm
      _ ≤ |q| := by rw [sq]; exact mul_le_of_le_one_left (abs_nonneg q) hq1
      _ ≤ q₀ := hq
  have hqs : 4 * C₀ * a * X * q ^ 2 ≤ 1 / 8 := by
    have h2 := key (4 * C₀ * a * X) q₀ (by positivity) hq₀0.le
      (by rw [hq₀]; exact min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left hq2
      (by positivity : (0 : ℝ) ≤ 4 * C₀ * a * X)
    linarith only [h2, h3]
  have hd8 : ((Fintype.card ι - 1 : ℕ) : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Nat.sub_le _ _
  have he : C₀ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε₁) ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hd8
      (by positivity : (0 : ℝ) ≤ 8 * C₀ * (L : ℝ) ^ 2 * ε₁)
    linarith only [h1, hε₁s]
  have hβe : C₀ * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ε₁ +
      2 * (a * (2 * q ^ 2 * X + 2 * q₁ ^ 2 * X₀))) ≤ 1 / 2 := by
    linarith only [he, hqs, hq₁s]
  exact sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add_of_lower (𝒰 U) _ Q
    Q₀ ha.le (W₁ * W₀ᴴ) hωW hC₀ hβe _ hmodel hdef hlow v

end Domain

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms sum_inv_sq_mul_norm_sq_le_four_mul_re_multiscaleOneFormOperator_add_of_lower

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms neg_le_half_sum_norm_curl_sq_add_re_torusHessianMatrixOn_sub

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms torusHessianMatrixOn_sub_add_eq_submatrix_univ_of_eq_dite

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_blockSchurNorm_scale_oneFormMass_add_le_of_rows

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_rows

end LatticeGauge.Multiscale
