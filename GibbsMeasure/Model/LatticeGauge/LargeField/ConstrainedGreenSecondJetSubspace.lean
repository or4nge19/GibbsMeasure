/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedGreenSubspace

/-!
# The Green operators with a multiplier term on a colour subspace

On the constraint surface the Hessian of the plaquette action is `H - Ξ`, `Ξ` the second jets of the
averages at a Lagrange multiplier. For a multiplier of size `B_φ L^{d j} / L^{4 j}` the operator
`H - ½ Cᴴ C - Ξ` is a perturbation of the kind admitted in
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_of_rows_contourFrame`, at the size
`ε + C_Ξ B_φ`: `exists_norm_inv_and_constrainedGreen_secondJet_mulVec_le_zpow_subrepresentation`.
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
/-- **The Green operators of the background Hessian with a multiplier term on a colour subspace,
every `L ≥ 2`**: in the situation of
`exists_norm_inv_and_constrainedGreen_mulVec_le_zpow_subrepresentation` let `φ` be a real multiplier
with `|φ(c, i)| ≤ B_φ L^{d j(c)} / L^{4 j(c)}` and `Ξ` the matrix of the second jets of the averages
of `𝔤`-valued fields at `φ`. There is `μ₀ > 0` such that for `0 < μ ≤ μ₀` there are `C ≥ 0`,
`B_* > 0`, `ε_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the geometry, the
background and the multiplier, such that for `0 ≤ ε ≤ ε_*` and `0 ≤ B_φ ≤ B_*` the operator
`T = G⁻¹(Q) + H - ½ Cᴴ C - Ξ` is invertible, and `T⁻¹` and `(1 - H₁ Q) T⁻¹` satisfy the same bounds
in the scale-weighted norms, with their covariant gradients. That `Q T⁻¹ Qᴴ` is invertible is not
part of the conclusion; where it is not, `H₁ = 0` by the convention for the inverse. -/
theorem exists_norm_inv_and_constrainedGreen_secondJet_mulVec_le_zpow_subrepresentation
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < Bs ∧ 0 < εs ∧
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
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((τᵣ ((b i : A) * (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
                (Pi.single ⟨q.1.1, q.1.2⟩ (Submodule.inclusion h𝔤 (b q.2))) :
                  selfAdjoint A)) : ℝ) : ℂ)) →
    let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ𝔤 (W l))
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) Q a +
      (torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W -
        ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ𝔤 (W l))) - Ξ).submatrix
            Subtype.val Subtype.val
    let Q₁ := Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
    IsUnit T ∧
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
        (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha (cH := cH + 1) (by positivity)
  obtain ⟨KQ, CΞ, hKQ, hCΞ, HR⟩ := exists_towerBlockSumAverage_rows_subrepresentation (ι := ι) b
    (τ := τᵣ) (fun x y ↦ congrArg Complex.re (htr x y)) hb h𝔤 hτ0 hL ha
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HR⟩ := HR q hq
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ₀ ↦ ?_⟩
  obtain ⟨C, εs, ϱs, νs, hC, hεs, H⟩ := H μ hμ hμμ₀ KQ hKQ
  refine ⟨C, εs / (2 * (CΞ + 1)), min (εs / 2) α₁, max ϱs (max ϱ₂ (4 * L)), max νs ν₁, hC,
    by positivity, lt_min (half_pos hεs) hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Q hQ φm Bφ hBφ0 hBφ hφ hφs Ξ hΞ ↦ ?_⟩
  simp only [max_le_iff, le_min_iff] at hϱ hN hε
  obtain ⟨hϱs, hϱ₂, hϱ4⟩ := hϱ
  have hCB : CΞ * Bφ ≤ εs / 2 := by
    rw [le_div_iff₀ (by positivity)] at hBφ
    nlinarith
  have hCB0 : 0 ≤ CΞ * Bφ := mul_nonneg hCΞ hBφ0
  have hW' {α : ℝ} (hα : ε ≤ α) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2 :=
    (hW p).trans (div_le_div_of_nonneg_right hα (sq_nonneg _))
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := HR N K k Ω hgeom hkK hN.2 ϱ hϱ₂ hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W (hW' hε.2) Q hQ
  refine H N K k Ω hgeom hkK hN.1 ϱ hϱs hsep W (ε + CΞ * Bφ) (by positivity) (by linarith)
    (hW' (by linarith)) Q h1 (fun c ↦ (h2 c).imp' ρ𝔤 fun _ h ↦ h) h3 _
    (((isHermitian_torusHessianMatrixOfFamily _ τᵣ univ W).sub
      ((isHermitian_conjTranspose_mul_self _).smul (show IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) by
        rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]))).sub (hΞ ▸ h6 φm hφs))
    fun v x ↦ ?_
  have hX := h5 φm Bφ hBφ0 hφ v x
  rw [← hΞ] at hX
  rw [sub_mulVec, euclideanField_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_euclideanField_torusHessianMatrixOfFamily_sub_half_curl_mulVec_le_iSup L k Ω b h𝔤 τ htr hb
      W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hε0 hgeom.one_le hgeom.nested hsep
      hϱ4 hR hW v x) hX).trans ?_)
  rw [← add_mul, ← add_div]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  calc _ = cH * ε + CΞ * Bφ := by rw [hcH]; ring
    _ ≤ _ := by nlinarith [mul_nonneg hcH0 hCB0]

end LatticeGauge.Multiscale
