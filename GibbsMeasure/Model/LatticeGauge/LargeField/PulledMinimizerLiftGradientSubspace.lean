/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PulledMinimizerLiftSubspace

/-!
# The gradient of the kernel of the lifted minimiser on a colour subspace

* `unitaryConj_sum_smul_sub_eq_of_conjRep`: the covariant difference of a field given by its
  coordinates in a basis of an invariant subspace;
* `exists_norm_grad_lift_pullbackGauge_constrainedMinimizer_single_le_subrepresentation`: the
  covariant gradient of the lift of the constrained minimiser for a datum on one retained row.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

section Coordinates

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {𝔤 : Submodule ℝ A}
  [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ 𝔤) (τ : A →L[ℝ] ℝ)
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)

/-- **The covariant difference of a synthesis is the synthesis of the covariant difference**:
`W(x, ν) Y(x + e_ν) W(x, ν)⋆ - Y(x) = ∑_i (D v)((x, ν), i) b_i` for `Y(x) = ∑_i v(x, i) b_i` and
`D` the covariant differences of the restricted conjugation. -/
theorem unitaryConj_sum_smul_sub_eq_of_conjRep {n : ℕ} [NeZero n]
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) (v : (ι → ZMod n) × κ → ℂ)
    (x : ι → ZMod n) (ν : ι) :
    unitaryConj (W ⟨x, ν⟩) (∑ i, v (x + Pi.single ν 1, i) • (b i : A)) -
        ∑ i, v (x, i) • (b i : A) =
      ∑ i, (torusDiffMatrix (fun l ↦ LinearMap.toEuclideanUnitary
        (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hW l)) b
          (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τ) hτ hb (hW l))) *ᵥ v)
            ((x, ν), i) • (b i : A) := by
  have h := euclideanField_covariantDiffMatrix_mulVec (Pi.single · 1)
    (fun l ↦ LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hW l)) b
      (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τ) hτ hb (hW l))) v x ν
  have hu := Unitary.sum_smul_toEuclideanUnitary_of_apply
    ((Unitary.conjRep ℝ A (W ⟨x, ν⟩)).restrict (hW ⟨x, ν⟩)) (W ⟨x, ν⟩) (fun _ ↦ rfl) b
    (Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τ) hτ hb (hW ⟨x, ν⟩))
    (euclideanField v (x + Pi.single ν 1))
  have hh := congrArg (fun z : EuclideanSpace ℂ κ ↦ ∑ i, z i • (b i : A)) h
  simp only [PiLp.sub_apply, sub_smul, sum_sub_distrib] at hh
  exact (hh.trans (congrArg (fun t ↦ t - ∑ i, euclideanField v x i • (b i : A)) hu)).symm

end Coordinates

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

open scoped Matrix.Norms.L2Operator in
/-- **The covariant gradient of the kernel of the lifted minimiser on a colour subspace, every
`L ≥ 2`** (T. Bałaban, CMP 102 (1985), 277, (46), p. 285): in the situation of
`exists_norm_lift_pullbackGauge_constrainedMinimizer_le_subrepresentation` let `Y` be the lift of
the datum `w` on one row `p`. Then
`‖W(l₋, ν) Y(l + e_ν) W(l₋, ν)⋆ - Y(l)‖ ≤ (η₀ + η₁ ε_J) e^{-δ D(r(l), a_p)} m_p⁻¹ ℓ(l)⁻¹ ‖w‖`, with
constants bound before the volume, the depth, the domain sequence and the background. -/
theorem exists_norm_grad_lift_pullbackGauge_constrainedMinimizer_single_le_subrepresentation
    [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ δ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < δ ∧ 0 ≤ η₀ ∧ 0 ≤ η₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
    ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let S := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Tπ := Sᴴ * H * S +
      D * multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι),
      let Y := fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ∑ i, (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          τ ((b q.2 : A) * (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) q.1))
            ((l.site, l.dir), i) • (b i : A)
      ‖unitaryConj (W ⟨l.site, ν⟩) (Y ⟨l.site + Pi.single ν 1, l.dir⟩) - Y l‖ ≤
        (η₀ + η₁ * εJ) * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * (layerScale L K Ω l.site)⁻¹ * ‖w‖ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, 0, 0, 1, 1, 0, 0, one_pos, le_rfl, le_rfl, one_pos, one_pos,
      fun N K Mc _ _ ϱ Ω hΩ _ W ε _ _ _ εJ _ _ _ Q _ ↦ ?_⟩
    intro Q' H D S Tπ M₀ p w l ν Y
    have hY : ∀ l, Y l = 0 := fun l ↦ Finset.sum_of_isEmpty _
    refine le_of_eq_of_le (b := 0) ?_ (by simp)
    rw [hY, hY, sub_zero, map_zero, norm_zero]
  obtain ⟨δ, C₀, C₁, εs, εJs, ϱ₁, νs, hδ, hC₀, hC₁, hεs, hεJs, H₁⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation
      (ι := ι) b τ htr hb h𝔤 hτ0 proj hproj hL ha
  obtain ⟨t, ht⟩ : ∃ t : A →L[ℂ] ℂ, ∀ z, t z = τ z :=
    ⟨PositiveContinuousLinearMap.ofClass τ, fun _ ↦ rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ i, ‖t‖ * ‖(b i : A)‖ := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : ℝ, S₂ = (∑ i, ‖(b i : A)‖) * Real.exp (δ * Fintype.card ι) * Cb :=
    ⟨_, rfl⟩
  have hSb : 0 ≤ ∑ i, ‖(b i : A)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS₂0 : 0 ≤ S₂ := by rw [hS₂]; positivity
  refine ⟨δ, S₂ * C₀, S₂ * C₁, εs, εJs, ϱ₁, νs, hδ, by positivity, by positivity, hεs, hεJs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hε hW εJ hεJ hεJs hJ Q hQ ↦ ?_⟩
  have hgeom := hΩ.isMultiscaleGeometry
  have h := (H₁ N K K Ω hgeom le_rfl hN ϱ hϱ hΩ.separated_of_one_le W ε hε0 hε hW εJ hεJ hεJs hJ
    Q hQ).2.2
  intro Q' H D S Tπ M₀ p w l ν Y
  have hB : 0 ≤ C₀ + C₁ * εJ := by positivity
  have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site
  -- the trace coordinates of the datum
  obtain ⟨F, hF⟩ : ∃ F : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A, F = Pi.single p w :=
    ⟨_, rfl⟩
  have hFp : F p = w := by rw [hF, Pi.single_eq_same]
  have hF0 : ∀ q, q ≠ p → F q = 0 := fun q hq ↦ by rw [hF, Pi.single_eq_of_ne hq]
  have hcF : ∀ q : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
      ‖euclideanField (fun r : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        τ ((b r.2 : A) * F r.1)) q‖ ≤ Cb * ‖F q‖ := fun q ↦ by
    refine (norm_euclideanField_le_sum _ q).trans ?_
    rw [hCb, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← ht, mul_assoc]
    exact (t.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg t))
  obtain ⟨u, hu⟩ : ∃ u, u = M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      τ ((b q.2 : A) * F q.1) := ⟨_, rfl⟩
  have hY : ∀ l, Y l = ∑ i, u ((l.site, l.dir), i) • (b i : A) := by
    rw [hu, hF]
    exact fun _ ↦ rfl
  have h1 := norm_apply_retained_mulVec_le_sum hΩ (constrainedMinimizer Tπ⁻¹ Q)
    (LinearMap.proj (l.site, ν) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).mulVecLin ∘ₗ
          LinearMap.funLeft ℂ ℂ fun s : (ι → ZMod (towerSize L N K)) × κ ↦ ((s.1, l.dir), s.2))
    l.site (B := (C₀ + C₁ * εJ) * (layerScale L K Ω l.site)⁻¹)
    (fun u g hg ↦ ((h u g hg l.site l.dir).2 ν).trans_eq (by ring))
    (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦ τ ((b q.2 : A) * F q.1))
  have h0 : ∀ q, q ≠ p → ‖euclideanField
      (fun r : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        τ ((b r.2 : A) * F r.1)) q‖ = 0 := fun q hq ↦
    le_antisymm ((hcF q).trans_eq (by rw [hF0 q hq, norm_zero, mul_zero])) (norm_nonneg _)
  have h2 := hcF p
  rw [hFp] at h2
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by rw [h0 q hq, mul_zero])
    (fun hp ↦ absurd (Finset.mem_univ p) hp)] at h1
  have h3 := exp_neg_mul_layerDist_le_mul_layerCorner hgeom hδ.le l.site
    (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
      towerCorner L N K p.1 p.2.1.site
    else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
      (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
  have h4 := unitaryConj_sum_smul_sub_eq_of_conjRep b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l))
    (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ u ((s.1, l.dir), s.2)) l.site ν
  rw [hY, hY]
  refine (congrArg norm h4).trans_le ((norm_sum_smul_le_mul_norm_euclideanField
    (fun i ↦ (b i : A)) _ (l.site, ν)).trans ((mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right h3
        (by positivity)) h2 (norm_nonneg _) (by positivity)) (by positivity)))) hSb).trans_eq ?_))
  · rw [hu]
    rfl
  · rw [hS₂]
    change _ * (_ * (_ * _ * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * _)) = _
    ring

end LatticeGauge.Multiscale
