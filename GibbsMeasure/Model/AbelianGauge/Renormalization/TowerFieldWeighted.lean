/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockDiagonalInverseNorm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockedDeterminantAllMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseWeighted

/-!
# The field `B⁻¹ 𝓡^* Ψ` of the photon tower is square integrable against the weight `det B`

QED3_supplement.tex l.4571-4575 (Theorem 5.16, proof, Step 6), used at a general block field in
Proposition 6.2, proof, Step 1 (l.5144-5161): "the function
`det B ‖B⁻¹ 𝓡^* Ψ_u‖² = ‖adj(B^+) 𝓡^* Ψ_u‖²` is bounded, and therefore `‖ψ‖²` [...] [is]
integrable", `ψ = b_⋆ B⁻¹ 𝓡^* Ψ_u`. Since `B` is block diagonal in the eigenspaces of `Σ_3`,
with blocks `B^+`, `B^-` of equal determinant modulus (`BlockedDeterminantAllMass`), the
weighted squared norm equals a function of `adj(B^±)` which is continuous everywhere. The
print's hypothesis `Σ_3 u = u` is not needed: for a vector with both components the right side
is the sum over the two blocks.

* `AbelianGauge.norm_det_towerBlockedOperator_mul_sum_norm_sq_inv_mulVec`: where `det B` is a
  unit, `|det B| ∑ₐ |(B⁻¹ x)ₐ|² = ∑ |adj(B^+) x^+|² + ∑ |adj(B^-) x^-|²`, at every real mass;
* `AbelianGauge.integrableOn_norm_det_mul_sum_norm_sq_inv_towerBlockedOperator_mulVec`: for
  every coarse vector `v`, `|det B| ∑ₐ |(B⁻¹ 𝓡^* v)ₐ|²` is integrable on the box wherever
  `det B` is a unit almost everywhere;
* `AbelianGauge.integrableOn_norm_det_mul_sum_norm_sq_inv_mulVec_of_constCoeff_ne_zero`: at the
  chamber spin matrices and the standard weights, for `L > 1` and `ρ ≥ 0`, at every real added
  mass and terminal field at which the scalar part of the density of the tower is nonzero.

Here `det B = |det B|` (`det_towerBlockedOperator_nonneg`), and `‖ψ‖²` is `b_k² L^{-3k}/48`
times the squared norm of the statement (the weight `1/48` of the chamber inner product and the
dilation factor `L^{-3k/2}` of the fine field of `exists_circle_towerCoarseOperator_sumRule`).
The integrability of `‖Φ‖²` and of `(ψ, ∇^*∇ψ)` (l.4575) is in `TowerSumRuleWeighted`.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Step 6 (l.4559-4575); Proposition 6.2, proof,
  Step 1 (l.5139-5184).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

section Weighted

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]
  {σ : Fin 3 → Matrix s s ℂ} (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **`det B ‖B⁻¹ x‖² = ‖adj(B^+) x^+‖² + ‖adj(B^-) x^-‖²`** (QED3_supplement.tex l.4571-4574):
for a Hermitian family `σ` and balanced weights, at the doubled family `diag(σ, -σ)`, at every
depth, real mass, terminal field and fluctuation at which `det B` is a unit, and every fine
vector `x`; `B^±` are the diagonal blocks of `B` in the index `(V × s) ⊕ (V × s)`. -/
theorem norm_det_towerBlockedOperator_mul_sum_norm_sq_inv_mulVec
    (hσ : ∀ μ, (σ μ).IsHermitian) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hB : IsUnit (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
      ζ).det)
    (x : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × (s ⊕ s) → ℂ) :
    ‖(towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A ζ).det‖ *
        ∑ a, ‖((towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
          ζ)⁻¹ *ᵥ x) a‖ ^ 2 =
      ∑ i, ‖((reindex (Equiv.prodSumDistrib _ s s) (Equiv.prodSumDistrib _ s s)
            (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
              ζ)).toBlocks₁₁.adjugate *ᵥ
          ((x ∘ (Equiv.prodSumDistrib _ s s).symm) ∘ Sum.inl)) i‖ ^ 2 +
        ∑ i, ‖((reindex (Equiv.prodSumDistrib _ s s) (Equiv.prodSumDistrib _ s s)
            (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
              ζ)).toBlocks₂₂.adjugate *ᵥ
          ((x ∘ (Equiv.prodSumDistrib _ s s).symm) ∘ Sum.inr)) i‖ ^ 2 := by
  obtain ⟨T₁, T₂, hT, hdet⟩ :=
    exists_reindex_towerBlockedOperator_eq_fromBlocks L hσ w hwb ρ k N q αχ m A ζ
  have hd : (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
      ζ).det = T₁.det * T₂.det := by
    rw [← det_reindex_self (Equiv.prodSumDistrib
      ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) s s), hT, det_fromBlocks_zero₂₁]
  have hT1 : T₁.det ≠ 0 := fun h0 ↦ hB.ne_zero (by rw [hd, h0, zero_mul])
  rw [hT, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
  exact Matrix.norm_det_mul_sum_norm_sq_inv_mulVec_of_reindex_eq_fromBlocks _ _ T₁ T₂ hT hT1
    hdet x

/-- **`det B ‖B⁻¹ 𝓡^* v‖²` is integrable on the box** (QED3_supplement.tex l.4571-4575, `ψ =
b_⋆ B⁻¹ 𝓡^* Ψ_u`; l.5144: the mean under the measure proportional to `det B mup`): for a
Hermitian family `σ` and balanced weights, at the doubled family, at every depth, real mass,
terminal field and radii at which `det B(A, E z)` is a unit for almost every `z` of the box,
and every coarse vector `v`: the function is almost everywhere a continuous one. -/
theorem integrableOn_norm_det_mul_sum_norm_sq_inv_towerBlockedOperator_mulVec
    (hσ : ∀ μ, (σ μ).IsHermitian) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (qb : Fin k → ℝ)
    (hae : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)),
      IsUnit (towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det)
    (v : (Fin 3 → ZMod N) × (s ⊕ s) → ℂ) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ‖(towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det‖ *
        ∑ a, ‖((towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q αχ m A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩))⁻¹ *ᵥ
          (blockLiftUnits (s := s ⊕ s)
            (fun v' : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
              towerBlockMap L k N v'.1)
            (fun v' ↦ towerSitePhase L k N q αχ A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) v'.1) *ᵥ v)) a‖ ^ 2)
      (towerBox (Fin 3) L (κ := κb) k N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hfl : Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((A, fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) :
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k) :=
    continuous_const.prodMk (continuous_pi fun i ↦ continuous_pi fun l ↦
      (continuous_apply (⟨i, l⟩ : TowerFluctCoord (Fin 3) L N k)).comp
        (continuous_towerFluctOfBasis bE k N))
  have hB := (continuous_towerBlockedOperator L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ k N q
    αχ m).comp hfl
  obtain ⟨-, hQ'⟩ := continuousOn_blockAverageUnits_blockLiftUnits (s := s ⊕ s) (n := 2)
    (S := Set.univ) (towerBlockMap L k N)
    (ψ := fun p : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k ↦
      towerSitePhase L k N q αχ p.1 p.2)
    (fun x ↦ (continuous_coe_towerSitePhase L k N q αχ x).continuousOn)
  have hx := ((continuousOn_univ.1 hQ').comp hfl).matrix_mulVec
    (continuous_const : Continuous fun _ : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦ v)
  have hF := (Matrix.continuous_sum_norm_sq_adjugate_toBlocks_mulVec (𝕜 := ℂ)
    (Equiv.prodSumDistrib ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) s s)).comp
    (hB.prodMk hx)
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) k N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine Integrable.congr (hF.continuousOn.integrableOn_compact hK) (hae.mono fun z hz ↦ ?_)
  exact (norm_det_towerBlockedOperator_mul_sum_norm_sq_inv_mulVec L w ρ hσ hwb k N q αχ m A _
    hz _).symm

end Weighted

section Tuned

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **`det B ‖B⁻¹ 𝓡^* v‖²` is integrable on the box wherever the scalar part of the density is
nonzero** (QED3_supplement.tex l.4571-4575, l.5144, l.5162): for `L > 1` and `ρ ≥ 0`, at the
chamber spin matrices and the standard weights, at every real added mass `m` of either sign and
every terminal field at which `𝓕(A; 0) ≠ 0`, for every coarse vector `v`; the lattice mass is
`μ + m`. -/
theorem integrableOn_norm_det_mul_sum_norm_sq_inv_mulVec_of_constCoeff_ne_zero (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      ‖(towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det‖ *
        ∑ a, ‖((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))⁻¹ *ᵥ
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v' : (Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3) ↦
              towerBlockMap L (j + 1) N v'.1)
            (fun v' ↦ towerSitePhase L (j + 1) N q αχ A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) v'.1) *ᵥ v)) a‖ ^ 2)
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  integrableOn_norm_det_mul_sum_norm_sq_inv_towerBlockedOperator_mulVec L
    ![6, 6 * √2, 6 * √2, 6] ρ isHermitian_pauli sum_smul_bondDirection_standard bE (j + 1) N q αχ
    (μ + m) A qb
    (ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero L bE ρ q αχ μ εv hL hρ m j N qb A
      hF) v

end Tuned

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.norm_det_towerBlockedOperator_mul_sum_norm_sq_inv_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_det_towerBlockedOperator_mul_sum_norm_sq_inv_mulVec

/-- info:
'AbelianGauge.integrableOn_norm_det_mul_sum_norm_sq_inv_towerBlockedOperator_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_norm_det_mul_sum_norm_sq_inv_towerBlockedOperator_mulVec

/-- info:
'AbelianGauge.integrableOn_norm_det_mul_sum_norm_sq_inv_mulVec_of_constCoeff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.integrableOn_norm_det_mul_sum_norm_sq_inv_mulVec_of_constCoeff_ne_zero
