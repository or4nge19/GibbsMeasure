/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDirichletRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianDecaySecondJet

/-!
# The part `E = H_P - ½ Cᴴ C - Ξ` on the `1`-forms of a domain

T. Bałaban, CMP 99 (1985), 389: the part `E` of (3.132), p. 422, on `Ω₀ = S`, `H_P` the Hessian
of the action of the plaquettes of `S` and `Ξ` the correction of the second jets of the rows
((3.134), (3.136), p. 422).

* `re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le`: the form of `E↾S`
  is at most the curl defect of `P` plus the form bound of `Ξ`;
* `sum_mul_norm_sq_le_re_multiscaleOneFormOperator_on_of_univ`: a lower bound of the torus
  operator compresses to `G_S⁻¹ + E↾S`;
* `sum_filter_layer_zero_mul_norm_sq_le_re_levelLineSum_submatrix`: the covariant line sums of
  level `0` control the `1`-forms of layer `0`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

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

/-- **The form of `H_P - ½ Cᴴ C - Ξ` on the `1`-forms of a domain is bounded above**: with
`‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` on the plaquettes of `P` and `|⟨w, Ξ w⟩| ≤ e ∑ ℓ⁻² ‖w‖²`, for every
`1`-form `v` of `S`, `Re ⟨v, (H_P - ½ Cᴴ C - Ξ)↾S v⟩ ≤ (8 (d - 1) L² κ₁ + e) ∑ ℓ⁻² ‖v‖²`:
`H_P - ½ Cᴴ C = Δ'_P + ½ (C_Pᴴ C_P - Cᴴ C)`, the second part is nonpositive
(`sum_norm_covariantCurlMatrixOn_mulVec_sq_le`) and `Δ'_P` is bounded by
`norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq`. -/
theorem re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ e : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hΞ : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ, ‖star w ⬝ᵥ (Ξ *ᵥ w)‖ ≤
      e * ∑ l : LatticeLink (ι → ZMod n) ι,
        (∑ i, ‖w ((l.site, l.dir), i)‖ ^ 2) / layerScale L k Ω l.site ^ 2)
    (S : Finset (ι → ZMod n)) (v : BondOn S κ → ℂ) :
    RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ P W -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W)) - Ξ).submatrix Subtype.val Subtype.val *ᵥ
        v)) ≤
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ + e) *
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
  have hD := norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus S
    (hessianCurlDefectOn b τ htr hb W P) (layerScale L k Ω)
    (norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq b τ htr hb W L k Ω P hκ₁ hL
      hΩ hsep hϱ hW) v
  have hX := norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus S Ξ (layerScale L k Ω)
    hΞ v
  have hq : ∀ X : Matrix (((ι → ZMod n) × (ι × ι)) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      RCLike.re (star (Function.extend Subtype.val v 0) ⬝ᵥ
        ((((1 / 2 : ℝ) : ℂ) • (Xᴴ * X)) *ᵥ Function.extend Subtype.val v 0)) =
        1 / 2 * ∑ r, ‖(X *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 := fun X ↦ by
    rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec,
      smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      re_star_dotProduct_self]
  have hC : RCLike.re (star v ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
        covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix Subtype.val Subtype.val *ᵥ v)) ≤
      0 := by
    rw [Matrix.star_dotProduct_submatrix_mulVec Subtype.val_injective, sub_mulVec,
      dotProduct_sub, map_sub, hq, hq]
    have := sum_norm_covariantCurlMatrixOn_mulVec_sq_le (𝒰 W) P
      (Function.extend Subtype.val v 0)
    linarith
  have e1 : (torusHessianMatrixOn b τᵣ P W -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W)) - Ξ).submatrix
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) =
      (hessianCurlDefectOn b τ htr hb W P).submatrix
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) +
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
          covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
            (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) -
        Ξ.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) := by
    ext i j
    simp only [hessianCurlDefectOn, Matrix.add_apply, Matrix.sub_apply, submatrix_apply]
    ring
  rw [e1, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, map_sub, map_add]
  have hD' := (RCLike.re_le_norm _).trans hD
  have hX' := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans hX)
  linarith

omit [PartialOrder A] [StarOrderedRing A] in
open scoped Matrix.Norms.L2Operator in
/-- **The lower bound of the torus operator compresses to a domain**: at the print's average of
the gauge functions, the tower block-sum rows of `S` and of the torus, and a matrix `E`, a
weighted lower bound `∑ ℓ⁻² ‖w‖² ≤ C Re ⟨w, (T + E↾) w⟩` on the `1`-forms of the torus gives the
same bound for `G_S⁻¹ + E↾S` on the `1`-forms of `S ⊇ Ω₁`
(`multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ'`,
`Matrix.star_dotProduct_submatrix_mulVec`). -/
theorem sum_mul_norm_sq_le_re_multiscaleOneFormOperator_on_of_univ
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (F : (ι → ℤ) → Finset (List (ι × Bool)))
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
    (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) {C : ℝ}
    (h : ∀ w : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖w i‖ ^ 2 ≤
        C * RCLike.re (star w ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (U l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) QT a +
          E.submatrix Subtype.val Subtype.val) *ᵥ w)))
    (v : BondOn S κ → ℂ) :
    ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) QS a +
        E.submatrix Subtype.val Subtype.val) *ᵥ v)) := by
  have hinj : Function.Injective (fun i : BondOn S κ ↦
      (⟨i.1, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) :=
    fun i j hij ↦ Subtype.ext (congrArg
      (fun w : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ w.1) hij)
  rw [multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ' b ρ hgeom F U ha hγ hQ hK S
    hS hsep QS hQS QT hQT E, Matrix.star_dotProduct_submatrix_mulVec hinj]
  refine le_of_eq_of_le ?_ (h _)
  exact (Matrix.sum_mul_norm_sq_extend hinj
    (fun w : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
      (layerScale L k Ω w.1.1.1 ^ 2)⁻¹) v).symm

/-- **The covariant line sums of level `0` control the `1`-forms of layer `0` on a domain**: the
form of `sum_filter_layer_zero_mul_norm_sq_le_re_towerLevelLineSum_submatrix` for the covariant
line sums `levelLineSumMatrix S o` of a unitary colour field, whose rows of level `0` are the
coordinates of their bonds (`levelLineSumMatrix_mulVec_apply_of_level_zero`). -/
theorem sum_filter_layer_zero_mul_norm_sq_le_re_levelLineSum_submatrix {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n)) (o : List ι)
    (V : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a)
    (v : BondOn S κ → ℂ) :
    ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (((levelLineSumMatrix S o L k Ω V)ᴴ *
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
        levelLineSumMatrix S o L k Ω V).submatrix
          Subtype.val Subtype.val *ᵥ v)) := by
  have hinj : Function.Injective
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) :=
    Subtype.val_injective
  obtain ⟨φ, hφ⟩ : ∃ φ : {i : BondOn S κ // layer k Ω i.1.1.1 = 0 ∧
      layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0} → LevelBond S L k Ω × κ,
      ∀ x, φ x = (⟨((⟨0, Nat.succ_pos k⟩, x.1.1.1.1), x.1.1.1.2),
        isLevelBond_zero_of_layer_eq_zero x.1 x.2.1 x.2.2⟩, x.1.1.2) :=
    ⟨_, fun _ ↦ rfl⟩
  have hφinj : Function.Injective φ := by
    intro x x' h
    rw [hφ, hφ] at h
    have h1 := congrArg (fun r : LevelBond S L k Ω × κ ↦ r.1.1.1.2) h
    have h2 := congrArg (fun r : LevelBond S L k Ω × κ ↦ r.1.1.2) h
    have h3 := congrArg Prod.snd h
    exact Subtype.ext (Subtype.ext (Prod.ext (Prod.ext h1 h2) h3))
  have hr : ∀ x, ((φ x).1.1.1.1 : ℕ) = 0 := fun x ↦
    (congrArg (fun r : LevelBond S L k Ω × κ ↦ (r.1.1.1.1 : ℕ)) (hφ x)).trans rfl
  have hw : ∀ x, levelBondWeight (Fintype.card ι) L (φ x).1.1.1.1 a = a := fun x ↦ by
    rw [hr x]
    unfold levelBondWeight
    rw [pow_zero, one_pow, div_one]
  have hw0 : ∀ r : LevelBond S L k Ω × κ, 0 ≤ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a :=
    fun r ↦ by
      unfold levelBondWeight
      exact div_nonneg ha (by positivity)
  have hval : ∀ x, (levelLineSumMatrix S o L k Ω V *ᵥ Function.extend Subtype.val v 0) (φ x) =
      v x.1 := fun x ↦ by
    rw [levelLineSumMatrix_mulVec_apply_of_level_zero o V _ (φ x) (hr x), hφ x]
    exact hinj.extend_apply v 0 x.1
  rw [Matrix.star_dotProduct_submatrix_mulVec hinj,
    re_star_dotProduct_conjTranspose_mul_diagonal_mul_mulVec]
  calc ∑ i ∈ univ.filter (fun i : BondOn S κ ↦ layer k Ω i.1.1.1 = 0 ∧
        layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0), a * ‖v i‖ ^ 2
      = ∑ x : {i : BondOn S κ // layer k Ω i.1.1.1 = 0 ∧
          layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0}, a * ‖v x.1‖ ^ 2 :=
        Finset.sum_subtype _ (fun x ↦ Finset.mem_filter.trans (and_iff_right (mem_univ x)))
          (fun i : BondOn S κ ↦ a * ‖v i‖ ^ 2)
    _ = ∑ x : {i : BondOn S κ // layer k Ω i.1.1.1 = 0 ∧
          layer k Ω (i.1.1.1 + Pi.single i.1.1.2 1) = 0},
          levelBondWeight (Fintype.card ι) L (φ x).1.1.1.1 a *
            ‖(levelLineSumMatrix S o L k Ω V *ᵥ Function.extend Subtype.val v 0) (φ x)‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hval x, hw x]
    _ = ∑ r ∈ univ.map ⟨φ, hφinj⟩, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(levelLineSumMatrix S o L k Ω V *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 :=
        (Finset.sum_map univ ⟨φ, hφinj⟩ fun r ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(levelLineSumMatrix S o L k Ω V *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2).symm
    _ ≤ ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(levelLineSumMatrix S o L k Ω V *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun r ↦ mul_nonneg (hw0 r) (sq_nonneg _)

end Domain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_submatrix_torusHessianMatrixOn_sub_half_curl_sub_le

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sq_le_re_multiscaleOneFormOperator_on_of_univ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_sq_le_re_multiscaleOneFormOperator_on_of_univ

/-- info:
'LatticeGauge.Multiscale.sum_filter_layer_zero_mul_norm_sq_le_re_levelLineSum_submatrix'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_filter_layer_zero_mul_norm_sq_le_re_levelLineSum_submatrix
