/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerGlue
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SaddleDeterminant

/-!
# The tower normaliser at the constant curvature backgrounds as one determinant

At the twisted constant curvature backgrounds `U_s = curvatureBackground L N K t₀ θ c s` the
regulated tower identity (`towerLogNormaliser_eq_curvatureBackground`, CMP-ID) is the logarithm of
one determinant, that of the saddle-point matrix of the gauge-fixed Hessian and the composed
constraint (`Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks`):

* `posDef_towerHessianMatrix_add_curvatureBackground`: **the regulated form at `U_s` is positive
  definite**, `(A + σ_totᵀ σ_tot + m^{d-4} Q_kᵀ Q_k).PosDef`, `m = L^k`, with the block-sum
  coercivity discharged (`exists_curvatureBackground_posDef_towerHessianMatrix_add` with
  `exists_forall_le_gaugeFixed_curvatureBackground`);
* `towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground`: **the normaliser of the
  tower at `U_s` is one determinant**,
  `∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]`
  at `U_s`, and that determinant is positive; the regulator and its weight do not appear.

The entries of the saddle-point matrix are those of the Hessian of the plaquette action, of the
axial slices and of the composed linearised average: no inverse enters. The realisation of this
matrix by magnetic periodizations of kernel families, from which the per-site limit of the
increment in `s` would follow, is not proved here.

## References

* T. Bałaban, *Renormalization group approach to lattice gauge field theories. I*, Comm. Math.
  Phys. 109 (1987), 249–301, (1.3)–(1.4): the normalisers `Z^{(j)}` of the effective action.
-/

@[expose] public section

open Matrix

namespace LatticeGauge

section Curvature

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **The regulated form at the constant curvature backgrounds is positive definite** (the
positivity `hPD` of `Matrix.towerLogNormaliser_eq_regulated_of_posDef` at `U_s`, with the
block-sum coercivity discharged): for `L ≥ 2`, a basis `b` orthonormal for a cyclic `τ` and every
tower with `2 R < L N`, at every `U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every `k ≤ K`,
`(A + σ_totᵀ σ_tot + m^{d-4} Q_kᵀ Q_k).PosDef`, `m = L^k`:
`exists_curvatureBackground_posDef_towerHessianMatrix_add` with `F = contourFamily`, `Γ = m⁻²`
and the coercivity `exists_forall_le_gaugeFixed_curvatureBackground`. -/
theorem posDef_towerHessianMatrix_add_curvatureBackground (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S +
        ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) • (Qᵀ * Q)).PosDef := by
  obtain ⟨κ₁, hκ₁, HP⟩ := exists_curvatureBackground_posDef_towerHessianMatrix_add (ι := ι) L
    (by omega) b τ hτ ho ho' (isContourChoice_contourFamily (ι := ι))
  obtain ⟨κ₂, hκ₂, K', hK', Hc⟩ := exists_forall_le_gaugeFixed_curvatureBackground (ι := ι) hL hτ hb
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk Q hQ S hS ↦ ?_⟩
  obtain ⟨R, hRN, hsol, -, hfix⟩ := Hc N K hN t₀ θ c s Θ hq hΘ (hκ.trans (min_le_right _ _)) U hU
    k hk _ rfl _ rfl
  have hm : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  exact HP N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _)) U hU k hk Q hQ S hS _ rfl _ rfl
    (fun _ ↦ ((((L : ℝ) ^ k) ^ 2)⁻¹)) (fun _ ↦ by positivity) hK' _ (zpow_pos hm _) R hRN hsol
    hfix

/-- **The normaliser of the tower at the constant curvature backgrounds is one determinant**: for
`L ≥ 2`, a basis `b` orthonormal for a cyclic `τ` and every tower with `2 R < L N`, at every `U_s`
with fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every `k ≤ K`, the
saddle-point matrix `[[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the gauge-fixed Hessian of the
plaquette action and the composed constraint has a positive determinant and
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]`
(`Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks` with the positivity
`posDef_towerHessianMatrix_add_curvatureBackground` and `hq`, `hA`, `hAD`, `hQD`, `hσD` at `U_s`).
The regulator of `towerLogNormaliser_eq_curvatureBackground` and its weight do not appear. -/
theorem towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      0 < (Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q)
        0).det ∧
      Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U)
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ * levelAxialSlice ι κ L N K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ U k 0 +
            (levelAxialSlice ι κ L N K o k 0)ᵀ * levelAxialSlice ι κ L N K o k 0) k =
        ((Fintype.card (levelCoordIndex ι κ L N (K - 0)) : ℝ) -
            Fintype.card (levelCoordIndex ι κ L N (K - k))) / 2 * Real.log (2 * Real.pi) -
          Real.log (Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q)
            0).det / 2 := by
  obtain ⟨κ₁, hκ₁, Hσ⟩ :=
    exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix (A := A) L b ho ho'
  obtain ⟨κ₂, hκ₂, Hq⟩ := exists_curvatureBackground_isUnit_det_gaussianStepMatrix (ι := ι) L b
  obtain ⟨r₃, hr₃, HQ⟩ := exists_towerConstraint_mul_towerGaugeMatrix_uniform (ι := ι) (A := A)
    (L := L) b
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr₃
  obtain ⟨κ₄, hκ₄, HP⟩ :=
    posDef_towerHessianMatrix_add_curvatureBackground (ι := ι) hL b τ hτ hb ho ho'
  refine ⟨min κ₁ (min κ₂ (min κ₃ κ₄)), lt_min hκ₁ (lt_min hκ₂ (lt_min hκ₃ hκ₄)),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk Q hQ S hS ↦ ?_⟩
  have h₁ := hκ.trans (min_le_left _ _)
  have h₂ := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hPD := HP N K hN t₀ θ c s Θ hq hΘ h₄ U hU k hk Q hQ S hS
  have e : Qᵀ * (((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) •
      (1 : Matrix (levelCoordIndex ι κ L N (K - k)) (levelCoordIndex ι κ L N (K - k)) ℝ)) * Q =
      ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) • (Qᵀ * Q) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← e] at hPD
  subst hU hQ hS
  obtain ⟨hA, hAD⟩ := towerHessianMatrix_curvatureBackground b τ hτ c hq k k
  have hqk : ∀ j < k, IsUnit (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j *
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j)ᵀ).det :=
    fun j hj ↦ Hq N K hN t₀ θ c s Θ hq hΘ h₂ j (hj.trans_le hk)
  exact ⟨Matrix.det_fromBlocks_transpose_neg_zero_pos _ hPD
      (Matrix.isUnit_det_towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k hqk),
    Matrix.towerLogNormaliser_eq_sub_log_det_fromBlocks
      (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) hA
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k hqk hAD
      (HQ N K _ (Hl N K t₀ θ c s Θ hq hΘ h₃) k hk) (Hσ N K t₀ θ c s Θ hq hΘ h₁ k hk) _ hPD⟩

end Curvature

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.posDef_towerHessianMatrix_add_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.posDef_towerHessianMatrix_add_curvatureBackground

/-- info:
'LatticeGauge.towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground
