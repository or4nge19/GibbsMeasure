/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenSubspace

/-!
# Coercivity of the pulled Hessian on a colour subspace

Let `𝔤` be a real subspace of the self-adjoint elements which is invariant under the conjugations.
On the `𝔤`-valued `1`-forms which vanish under the averages `Q` and under `R Dᴴ`, the pulled Hessian
is bounded below by `ℓ⁻²`, for every `L ≥ 2`. The gauge averages are those of the colour of `𝔤`
along the tower of the background, the kernel of `PulledMinimizerSubspace` and
`PulledFormGreenSubspace`, so the bound applies to the operators of these files. The torus, the
plaquettes, the averages and the invariance of `𝔤` are read as in `PulledFormGreenNormSubspace`.

* `exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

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
/-- **Coercivity of the pulled Hessian and the energy bound of its constrained Green operator on a
colour subspace, every `L ≥ 2`**: `𝔤` is a real subspace of the self-adjoint elements invariant
under the conjugations, `b` a basis of `𝔤` orthonormal for `re τ (x y)`, a form which is definite on
the self-adjoint elements. There are `C > 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume,
the depth, the geometry and the background, with the following property at every background with
`‖W(∂p) - 1‖ ≤ α_* ℓ(p)⁻²`. Let `Δ_π = Sᴴ H S`, `S = 1 - D G' R Dᴴ`, be the pulled Hessian on
`𝔤`-valued fields and `Z` the space of the `v` with `Q v = 0` and `R Dᴴ v = 0`. Then
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, Δ_π v⟩` on `Z`. If moreover `Re ⟨v, Ξ v⟩ ≤ δ ∑ ℓ⁻² ‖v‖²` on `Z` and
`C δ < 1`, the constrained Green operator `u` of `Δ_π - Ξ` on `Z` exists and satisfies
`∑ ℓ⁻² ‖u f‖² ≤ (C / (1 - C δ))² ∑ ℓ² ‖f‖²`. -/
theorem exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C αs ϱs : ℝ, ∃ νs : ℕ, 0 < C ∧ 0 < αs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          αs / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
    let Q' := cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let S := 1 - D * multiscaleLandauGauge univ L k Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sᴴ * H * S
    let Z := LinearMap.ker (Q.toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)
    let Γ := fun i : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω i.1.1 ^ 2)⁻¹
    (∀ v ∈ Z, ∑ i, Γ i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v.ofLp ⬝ᵥ (Δπ *ᵥ v.ofLp))) ∧
    ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (δ : ℝ), C * δ < 1 →
      (∀ v ∈ Z, RCLike.re (star v.ofLp ⬝ᵥ (Ξ *ᵥ v.ofLp)) ≤ δ * ∑ i, Γ i * ‖v i‖ ^ 2) →
      ∃ hp : Z.IsPosOn ((Δπ - Ξ).toEuclideanLin.restrictScalars ℝ),
        ∀ f : EuclideanSpace ℂ (((ι → ZMod (towerSize L N K)) × ι) × κ),
          let u : EuclideanSpace ℂ (((ι → ZMod (towerSize L N K)) × ι) × κ) :=
            Z.constrainedGreen ((Δπ - Ξ).toEuclideanLin.restrictScalars ℝ) hp f
          ∑ i, Γ i * ‖u i‖ ^ 2 ≤ (C / (1 - C * δ)) ^ 2 * ∑ i, ‖f i‖ ^ 2 / Γ i := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨γ, ε₁, ϱ₁, -, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame_subrepresentation
    (ι := ι) b (τ := τᵣ) hτ hb hL ha
  have hg : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
  obtain ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀, H⟩ :=
    hΦ.exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le_of_rows b h𝔤 τ htr hb (ρ := ρ𝔤)
      (Cρ := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) (by positivity)
      (fun u ↦ Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
        (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha hε₁ (by positivity)
        (2 * (Fintype.card ι + 1) * L)
  obtain ⟨KQ, _, -, -, HR⟩ := exists_towerBlockSumAverage_rows_subrepresentation (ι := ι) b
    (τ := τᵣ) hτ hb h𝔤 hτ0 hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HR⟩ := HR q₀ hq₀
  refine ⟨2 * K₃, min ε₀ α₁, max ϱ₀ ϱ₂, max 4 ν₁, by positivity, lt_min hε₀ hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  have hL0 : 0 < L := by omega
  have hW' {α : ℝ} (hα : min ε₀ α₁ ≤ α) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2 :=
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have hl (μ : ι) : μ ∈ (univ : Finset ι).toList := mem_toList.2 (mem_univ μ)
  have hvol : 4 * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc 4 * L ^ k ≤ N * L ^ K := Nat.mul_le_mul hN.1 (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  obtain ⟨h1, h2, h3, h4, -⟩ := HR N K k Ω hgeom hkK hN.2 ϱ hϱ.2 hsep univ.toList
    (nodup_toList _) hl W (hW' (min_le_right _ _)) Q hQ
  have key := H N K (Nat.zero_le _) k Ω hkK hgeom hvol ϱ hϱ.1 hsep univ.toList (nodup_toList _) hl
    contourFamily isContourChoice_contourFamily W (hW' (min_le_left _ _)) W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) rfl (hW' (min_le_left _ _)) q₀ KQ
    (abs_of_pos hq₀).le Q ⟨h1, fun c ↦ (h2 c).imp' ρ𝔤 fun _ h ↦ h, h3, h4⟩
  intro Q' H D R S Δπ Z Γ
  have hΓ (i) : 0 < Γ i := inv_pos.2 (pow_pos (layerScale_pos hL0 _) 2)
  -- the form of the diagonal matrix `Γ / (2 K₃)`
  have hdiag : ∀ v : EuclideanSpace ℂ (((ι → ZMod (towerSize L N K)) × ι) × κ),
      RCLike.re (star v.ofLp ⬝ᵥ (diagonal (fun i ↦ (((2 * K₃)⁻¹ * Γ i : ℝ) : ℂ)) *ᵥ v.ofLp)) =
        (2 * K₃)⁻¹ * ∑ i, Γ i * ‖v i‖ ^ 2 := fun v ↦ by
    simp only [dotProduct, mulVec_diagonal, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    exact (Complex.ofReal_re _).trans (mul_assoc _ _ _)
  obtain ⟨hp, -⟩ := key (diagonal fun i ↦ (((2 * K₃)⁻¹ * Γ i : ℝ) : ℂ)) (2 * K₃)⁻¹
    (by rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hK₃.ne']; norm_num) fun v _ ↦ (hdiag v).le
  have hinner (x y : EuclideanSpace ℂ (((ι → ZMod (towerSize L N K)) × ι) × κ)) :
      inner ℝ x y = RCLike.re (star x.ofLp ⬝ᵥ y.ofLp) := by
    change inner ℝ x y = (RCLike.reLm : ℂ →ₗ[ℝ] ℝ) (star x.ofLp ⬝ᵥ y.ofLp)
    rw [dotProduct, map_sum]
    simp only [PiLp.inner_apply, real_inner_eq_re_inner ℂ, RCLike.inner_apply,
      RCLike.reLm_coe, Pi.star_apply, RCLike.star_def, mul_comm]
  have hco : ∀ v ∈ Z, ∑ i, Γ i * ‖v i‖ ^ 2 ≤
      2 * K₃ * RCLike.re (star v.ofLp ⬝ᵥ (Δπ *ᵥ v.ofLp)) := fun v hv ↦ by
    have h : 0 ≤ RCLike.re (star v.ofLp ⬝ᵥ ((Δπ - diagonal fun i ↦
        (((2 * K₃)⁻¹ * Γ i : ℝ) : ℂ)) *ᵥ v.ofLp)) := by
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · exact (hp v hv hv0).le.trans_eq (hinner _ _)
    rw [sub_mulVec, dotProduct_sub, map_sub, hdiag, sub_nonneg,
      inv_mul_le_iff₀ (by positivity)] at h
    exact h
  exact ⟨hco, fun Ξ δ hδ hΞ ↦
    Matrix.exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le Z hΓ (by positivity) hδ hco hΞ⟩

end LatticeGauge.Multiscale
