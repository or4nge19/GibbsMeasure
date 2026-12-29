/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauTowerColour

/-!
# Covariant averages under an intertwiner of the colours

Let `J` be a linear map between two colour spaces which intertwines two unitary colours `ρ` and
`σ` of one group: `σ(u) J = J ρ(u)`. Every operator of a background built from the transports is
then intertwined by `J`, one colour value at a time.

* `contourFrame_apply_of_intertwines`: the averaged contour variables of a tower;
* `Multiscale.levelLineSum_of_intertwines`, `Multiscale.torusDiffMatrix_mulVec_of_intertwines`,
  `Multiscale.cellKernelMatrix_mulVec_of_intertwines`: the line sums of the levels, the covariant
  differences and the cell averages;
* `Multiscale.adjointColour_piLpExtendByZero`: extension by zero along an adapted orthonormal
  basis intertwines the colour of a stable subspace with the adjoint colour.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge

section Frame

variable {ι B E₁ E₂ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra B]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  {ρ : unitary B → unitary (E₁ →L[ℂ] E₁)} {σ : unitary B → unitary (E₂ →L[ℂ] E₂)}
  {L N K : ℕ}

/-- An intertwiner of two colours intertwines the averaged contour variables: the background tower
is built in `B`, and each transport is represented before the mean is taken. -/
theorem contourFrame_apply_of_intertwines (J : E₁ →ₗ[ℂ] E₂)
    (hJ : ∀ u v, (σ u : E₂ →L[ℂ] E₂) (J v) = J ((ρ u : E₁ →L[ℂ] E₁) v))
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (m : ℕ)
    (x : ι → ZMod (towerSize L N K)) (v : E₁) :
    contourFrame (E₂ →L[ℂ] E₂) L N K F U m x σ (J v) =
      J (contourFrame (E₁ →L[ℂ] E₁) L N K F U m x ρ v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    simp only [contourFrame_succ, mul_apply_eq_comp, ih, contourStep, smul_apply, sum_apply, hJ,
      map_sum, LinearMap.map_smul_of_tower]

end Frame

namespace Multiscale

variable {ι κ η : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] {n : ℕ} [NeZero n]
  (J : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ η)

omit [DecidableEq κ] [DecidableEq η] in
/-- The line sums of a level at two intertwined colours of one group-valued field. -/
theorem levelLineSum_of_intertwines {G : Type*} [Group G]
    {ρ : G →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {σ : G →* unitary (EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)}
    (hJ : ∀ u v, (σ u : EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η) (J v) =
      J ((ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v))
    (o : List ι) (L j : ℕ) (U : LatticeLink (ι → ZMod n) ι → G)
    {v : ((ι → ZMod n) × ι) × κ → ℂ} {w : ((ι → ZMod n) × ι) × η → ℂ}
    (hw : ∀ x, euclideanField w x = J (euclideanField v x)) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j (fun l ↦ σ (U l)) w y μ =
      J (levelLineSum o L j (fun l ↦ ρ (U l)) v y μ) := by
  simp only [levelLineSum, map_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  have hρ : (fun l ↦ ρ (U l)) = ρ ∘ U := rfl
  have hσ : (fun l ↦ σ (U l)) = σ ∘ U := rfl
  simp only [blockTransport, lineTransport, hρ, hσ, ← map_pathHolonomy, ← map_mul, hw, hJ]

/-- The covariant differences at two intertwined unitary fields. -/
theorem torusDiffMatrix_mulVec_of_intertwines
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {V : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)}
    (hJ : ∀ l v, (V l : EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η) (J v) =
      J ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v))
    {v : (ι → ZMod n) × κ → ℂ} {w : (ι → ZMod n) × η → ℂ}
    (hw : ∀ x, euclideanField w x = J (euclideanField v x)) (x : (ι → ZMod n) × ι) :
    euclideanField (torusDiffMatrix V *ᵥ w) x = J (euclideanField (torusDiffMatrix U *ᵥ v) x) := by
  have hV := euclideanField_covariantDiffMatrix_mulVec (Pi.single · 1) V w x.1 x.2
  have hU := euclideanField_covariantDiffMatrix_mulVec (Pi.single · 1) U v x.1 x.2
  rw [torusDiffMatrix, torusDiffMatrix, hV, hU, hw, hw, hJ, map_sub]

/-- The cell averages of two intertwined kernels. -/
theorem cellKernelMatrix_mulVec_of_intertwines {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    {M' : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η}
    (hJ : ∀ c x v, M' c x (J v) = J (M c x v))
    {v : (ι → ZMod n) × κ → ℂ} {w : (ι → ZMod n) × η → ℂ}
    (hw : ∀ x, euclideanField w x = J (euclideanField v x)) (c : ι → ZMod n) :
    euclideanField (cellKernelMatrix L k Ω M' *ᵥ w) c =
      J (euclideanField (cellKernelMatrix L k Ω M *ᵥ v) c) := by
  have h : euclideanField (cellKernelMatrix L k Ω M *ᵥ v) c =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), M c x (euclideanField v x) := by
    ext i
    exact cellKernelMatrix_mulVec v c i
  ext i
  rw [h, map_sum]
  refine (cellKernelMatrix_mulVec w c i).trans ?_
  simp only [hw, hJ]

omit [DecidableEq κ] [DecidableEq η] in
/-- Extension by zero in the colour factor, read at a site. -/
theorem euclideanField_extend {X : Type*} (e : κ ↪ η) (v : X × κ → ℂ) (x : X) :
    euclideanField (extend (fun p : X × κ ↦ (p.1, e p.2)) v 0) x =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ e (euclideanField v x) := by
  have he : Injective (fun p : X × κ ↦ (p.1, e p.2)) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp
  ext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    simp only [LinearIsometry.piLpExtendByZero_apply_ofLp, e.injective.extend_apply]
    exact he.extend_apply v 0 (x, i)
  · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hi]
    exact extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ hi ⟨p.2, congrArg Prod.snd hp⟩

variable {A : Type*} [CStarAlgebra A] {𝔤 : Submodule ℝ A} {τ : A →L[ℝ] ℝ}
  (b : Module.Basis κ ℝ 𝔤) (B : Module.Basis η ℝ (selfAdjoint A))
  (e : κ ↪ η) (he : ∀ i, (B (e i) : A) = b i)
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
  (hB : ∀ i j, τ ((B i : A) * B j) = if i = j then 1 else 0)

include he in
/-- **The colour of a stable subspace is a reducing block of the adjoint colour**: extension by
zero along an adapted orthonormal basis intertwines the two. -/
theorem adjointColour_piLpExtendByZero (u : unitary A)
    (hu : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u)) (v : EuclideanSpace ℂ κ) :
    (selfAdjoint.adjointColour B τ hτ hB u :
      EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η) (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e v) =
      LinearIsometry.piLpExtendByZero 2 ℂ ℂ e
        ((LinearMap.toEuclideanUnitary ((Unitary.conjRep ℝ A u).restrict hu) b
          (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb hu) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v) := by
  obtain ⟨h₁, h₂, -⟩ := adjointColour_apply_single_of_inclusion b B e he hτ hb hB u hu
  have h : (selfAdjoint.adjointColour B τ hτ hB u :
      EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η).toLinearMap ∘ₗ
        (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e).toLinearMap =
      (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e).toLinearMap ∘ₗ
        (LinearMap.toEuclideanUnitary ((Unitary.conjRep ℝ A u).restrict hu) b
          (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb hu) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ).toLinearMap := by
    refine (EuclideanSpace.basisFun κ ℂ).toBasis.ext fun j ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply,
      LinearIsometry.coe_toLinearMap, ContinuousLinearMap.coe_coe]
    rw [show LinearIsometry.piLpExtendByZero 2 ℂ ℂ e (EuclideanSpace.single j (1 : ℂ)) =
      EuclideanSpace.single (e j) 1 from LinearIsometry.piLpExtendByZero_apply_single e j 1]
    ext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hi
      rw [h₁, LinearIsometry.piLpExtendByZero_apply_ofLp]
      exact (e.injective.extend_apply _ _ i).symm
    · rw [h₂ i hi, LinearIsometry.piLpExtendByZero_apply_eq_zero hi]
  exact LinearMap.congr_fun h v

end Multiscale

end LatticeGauge
