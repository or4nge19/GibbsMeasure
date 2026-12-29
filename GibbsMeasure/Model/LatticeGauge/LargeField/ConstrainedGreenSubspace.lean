/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RowContourSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementRows

/-!
# The Green operators of the background Hessian on a colour subspace

For a real subspace `𝔤` of the self-adjoint elements which is invariant under the conjugations, the
operator `T = G⁻¹(Q) + Δ'` is formed from objects compressed to `𝔤`: the averages `Q`, the gauge
averages, the covariant curl and the Hessian of the plaquette action, `Δ'` being the Hessian minus
half the square of the curl. `T` is then inverted on `𝔤`; no inverse is compressed.

* `exists_isUnit_and_posDef_subrepresentation`: the invertible operators of the gauge-fixed Hessian
  at small plaquettes;
* `exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation`: at small plaquettes `T`
  is positive definite and `Q T⁻¹ Qᴴ` is invertible, and `T⁻¹` and the constrained Green operator
  are bounded in the scale-weighted norms, with their covariant gradients, for every `L ≥ 2`.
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

open scoped Matrix.Norms.L2Operator in
/-- **The invertible operators of the gauge-fixed Hessian on a colour subspace, every `L ≥ 2`**:
for a subspace `𝔤` of the self-adjoint elements invariant under the conjugations and `Q` the matrix
of the trace coordinates of the block-sum averages of `𝔤`-valued fields, at plaquettes with
`‖W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²`, `ε₀` bound before the volume, the depth, the geometry and the background:
`G'⁻¹` and `Q' G'² Q'ᴴ` are invertible, `Q (D v) = 0` whenever `Q' v = 0`, and
`T = H + D R Dᴴ + Qᴴ w Q` is positive definite with `Q T⁻¹ Qᴴ` invertible. All operators act on
`𝔤`-valued fields. -/
theorem exists_isUnit_and_posDef_subrepresentation [Nonempty ι] [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ε₀ ϱ₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
    ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ𝔤 (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ ρ𝔤 (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) *ᵥ v = 0 →
        Q *ᵥ ((torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        T = torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W +
          (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ ρ𝔤 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) a *
            ((torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id Subtype.val)ᴴ +
          Qᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q →
        T.PosDef ∧ IsUnit (Q * T⁻¹ * Qᴴ).det := by
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame_subrepresentation
    (ι := ι) b (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb hL ha
  have hg : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
  obtain ⟨ϱP, εP, q₀, νP, hεP, hq₀, HP⟩ := hΦ.exists_premises_of_rows_conjRep b h𝔤 τ htr hb
    (ρ := ρ𝔤) (Cρ := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) (by positivity)
    (fun u ↦ Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha hγ hε₁ (by positivity)
      (2 * (Fintype.card ι + 1) * L)
  obtain ⟨KQ, _, -, -, HR⟩ := exists_towerBlockSumAverage_rows_subrepresentation (ι := ι) b
    (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb h𝔤 hτ0 hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HR⟩ := HR q₀ hq₀
  refine ⟨min εP α₁, max ϱP ϱ₂, max νP ν₁, lt_min hεP hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  have hW' {α : ℝ} (hα : min εP α₁ ≤ α) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2 :=
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  have hl (μ : ι) : μ ∈ (univ : Finset ι).toList := mem_toList.2 (mem_univ μ)
  obtain ⟨h1, h2, h3, h4, -⟩ := HR N K k Ω hgeom hkK hN.2 ϱ hϱ.2 hsep univ.toList
    (nodup_toList _) hl W (hW' (min_le_right _ _)) Q hQ
  exact HP N K hN.1 k Ω hkK hgeom ϱ hϱ.1 hsep univ.toList (nodup_toList _) hl contourFamily
    isContourChoice_contourFamily W (hW' (min_le_left _ _)) W
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) rfl (hW' (min_le_left _ _)) q₀ KQ
    (abs_of_pos hq₀).le Q ⟨h1, fun c ↦ (h2 c).imp' ρ𝔤 fun _ h ↦ h, h3, h4⟩

open scoped Matrix.Norms.L2Operator in
/-- **The Green operator and the constrained Green operator of the background Hessian on a colour
subspace, every `L ≥ 2`**: `𝔤` is a real subspace of the self-adjoint elements invariant under the
conjugations, `b` a basis of `𝔤` orthonormal for `re τ (x y)`, a form which is definite on the
self-adjoint elements, `ρ` the colour of `𝔤`. There is `μ₀ > 0` such that for `0 < μ ≤ μ₀` there are
`C ≥ 0`, `ε_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the geometry and the
background, with the following property at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`. Let `Q` be the matrix of the trace coordinates of the block-sum averages of
`𝔤`-valued fields and `T = G⁻¹(Q) + H - ½ Cᴴ C = H + D R Dᴴ + Qᴴ w Q`, `H` the Hessian of the
plaquette action on `𝔤`-valued fields, `C` and `D` the covariant curl and derivative at `ρ(W)` (the
operator `Δ_a` of T. Bałaban, CMP 99 (1985), 389, (3.111), p. 417, there with Dirichlet conditions,
here on the torus). Then `T` is positive definite and `Q T⁻¹ Qᴴ` is invertible, and for a source
`‖f(z)‖ ≤ B ℓ(z)^p e^{-r₁ D(r(z), c)}`, `|p| ≤ 3`, `r₁ ≥ μ/256`, the fields `T⁻¹ f` and
`(1 - H₁ Q) T⁻¹ f`, `H₁ = T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹`, are at most
`C L^{|p|} B ℓ(x)^{p+2} e^{-(μ/256) D(r(x), c)}` and their covariant gradients at most the same with
`ℓ(x)^{p+1}`.

AGAINST THE PRINT (Theorem 3.3, p. 399, there): the value and the gradient are bounded, not the
other entries of (3.42)–(3.47); the bound of the plaquettes stands for (3.35), and the averages of
`contourFamily` for those with one contour for each site. That `𝔤` is invariant under all unitaries
is more than its invariance under a gauge group with Lie algebra `𝔤`. The rows of `Q` are the
averages times `L^{d j}` (`levelBondAverageMatrix`). -/
theorem exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W k Ω →
    let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ𝔤 (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) Q a +
      (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))).submatrix
            Subtype.val Subtype.val
    let Q₁ := Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
    T.PosDef ∧ IsUnit (Q₁ * T⁻¹ * Q₁ᴴ).det ∧
    ∀ p : ℤ, p.natAbs ≤ 3 → ∀ (c : ι → ZMod (towerSize L N K))
      (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (B r₁ : ℝ),
      μ / 8 / 32 ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N K)) (ν₂ : ι),
        ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (z, ν₂)‖ ≤
          B * layerScale L k Ω z ^ p *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω z) c))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν₁ : ι),
      ∀ g ∈ ({T⁻¹ *ᵥ f, ((1 - constrainedMinimizer T⁻¹ Q₁ * Q₁) * T⁻¹) *ᵥ f} : Set _),
        ‖euclideanField (fun b' ↦ g ⟨b', Or.inl (mem_univ _)⟩) (x, ν₁)‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 2) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) ∧
        ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ
            fun s ↦ g ⟨((s.1, ν₁), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          C * (L : ℝ) ^ p.natAbs * B * layerScale L k Ω x ^ (p + 1) *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c)) := by
  obtain ⟨cH, hcH⟩ : ∃ cH : ℝ, cH = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
        4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcH0 : 0 ≤ cH := by rw [hcH]; positivity
  have hR : (2 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 * (Fintype.card ι + 1) * L by nlinarith)
  obtain ⟨q, μ₀, hq, hμ₀, H⟩ :=
    exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame (ι := ι) ρ𝔤
      (Cρ := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) (by positivity)
      (fun u ↦ Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b
        (fun x y ↦ congrArg Complex.re (htr x y)) hb
        (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha hcH0
  obtain ⟨KQ, _, hKQ, -, HR⟩ := exists_towerBlockSumAverage_rows_subrepresentation (ι := ι) b
    (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb h𝔤 hτ0 hL ha
  obtain ⟨εP, ϱP, νP, hεP, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HR⟩ := HR q hq
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ₀ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, νs, hC, hεs, H⟩ := H μ hμ hμμ₀ KQ hKQ
  refine ⟨C, min εs (min α₁ εP), max (max ϱs ϱ₂) (max ϱP (4 * L)), max νs (max ν₁ νP), hC,
    lt_min hεs (lt_min hα₁ hεP),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Q hQ ↦ ?_⟩
  simp only [max_le_iff, le_min_iff] at hϱ hN hε
  obtain ⟨⟨hϱs, hϱ₂⟩, hϱP, hϱ4⟩ := hϱ
  have hW' {α : ℝ} (hα : ε ≤ α) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2 :=
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  obtain ⟨-, -, -, hpos⟩ := HP N K k Ω hgeom hkK hN.2.2 ϱ hϱP hsep W (hW' hε.2.2) Q hQ
  obtain ⟨h1, h2, h3, -⟩ := HR N K k Ω hgeom hkK hN.2.1 ϱ hϱ₂ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W (hW' hε.2.1) Q hQ
  have key := H N K k Ω hgeom hkK hN.1 ϱ hϱs hsep W ε hε0 hε.1 hW Q h1
    (fun c ↦ (h2 c).imp' ρ𝔤 fun _ h ↦ h) h3
    (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W -
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l))))
    ((isHermitian_torusHessianMatrixOfFamily _ τᵣ univ W).sub
      ((isHermitian_conjTranspose_mul_self _).smul (show IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) by
        rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]))) fun v x ↦
    (norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup L k Ω b h𝔤 τ
      htr hb W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hε0 hgeom.one_le
      hgeom.nested hsep hϱ4 hR hW v x).trans (le_of_eq (by rw [hcH]; ring))
  have hTQ := posDef_and_isUnit_multiscaleOneFormOperator_add_of_posDef L k Ω _ _ a Q _ _ rfl
    (hpos _ rfl).1 (hpos _ rfl).2
  exact ⟨hTQ.1, hTQ.2, key.2⟩

end LatticeGauge.Multiscale
