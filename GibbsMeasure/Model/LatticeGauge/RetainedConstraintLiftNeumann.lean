/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLiftFlat
public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.NeumannComposite

/-!
# The lift at a background near the flat field: the Neumann series from the flat lift

AGAINST THE PRINT, FIRST: on the finest torus of the tower with every bond of the first domain
constrained (the print's operators are on `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99
(1985), 389, p. 417); at the backgrounds near the flat field of
`norm_towerBlockSumAverageNormalized_sub_one_le_of_near` (plaquettes within `α₀ η²`, links within
`β η` of `1`, `η = L^{-K}`) and of `TowerLoopsNear`, not at the print's regular backgrounds; the
smallness condition carries the factor `L^K` and is NOT uniform in the depth; the right inverse
is the first clause of CMP 102 (1985), 277, (45), p. 285, only (the second clause `R D* H B = 0`
is not proved at `U`).

* `exists_norm_fderiv_structureNewCoordC_sub_one_le`: the derivatives at `0` of the retained rows
  at `U` and at `1` on the layered space differ by at most `2 L^K Θ e^Θ` in operator norm,
  `Θ = blockSumCompareConst`: the rows are `Q^B_j(U) (ℜ B) + i Q^B_j(U) (ℑ B)`
  (`exists_fderiv_structureNewCoordC_layer`), `Q^B_j = L^{K-j}` times the normalised average,
  whose difference from the flat one is bounded by
  `norm_towerBlockSumAverageNormalized_sub_one_le_of_near`.
* `exists_retainedRowMatrix_mul_neumann_eq_one`: with `H` the flat variational operator
  (`towerFlatVariationalH`, `‖H‖ ≤ η′`) and its matrix `H₁` (`Q̂(1) H₁ = 1`), if
  `δ = 2 L^K Θ e^Θ η′ < 1`, then `H₀ = H₁ (Q̂(U) H₁)⁻¹` satisfies `Q̂(U) H₀ = 1`, its lift is the
  Neumann series `∑ₙ H (-(Φ′_U(0) - Φ′_1(0)) H)ⁿ` and has norm at most `η′ / (1 - δ)`
  (`ContinuousLinearMap.comp_comp_ringInverse_one_add_sub_comp`,
  `exists_retainedRowMatrix_mul_toMatrix_eq_one`).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.14)–(3.15), p. 393.
* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (44)–(46), p. 285.
-/

@[expose] public section

open Complex
open scoped Matrix Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqRetainedRows

variable (A L) in
/-- **The derivative of the retained rows near the flat field** (AGAINST THE PRINT, FIRST: on the
finest torus, the print's operators being on `Ω₀` with Dirichlet conditions; at the backgrounds
of `norm_towerBlockSumAverageNormalized_sub_one_le_of_near` and `TowerLoopsNear`; the bound
carries the factor `L^K`, NOT uniform in the depth): there is `r > 0` (that of
`exists_fderiv_structureNewCoordC_layer`) such that for `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`,
every domain sequence `Ω`, family of rows `R`, background `U` with `TowerLoopsNear r U`, plaquettes
within `α₀ η²` and links within `β η` of `1` (`η = L^{-K}`, `2 α₀ < stepCompareRadius`,
`432 κ² α₀ ≤ 1/3`), the derivatives at `0` of `Z ↦ (Q_{K-j}(U, Z)_b)` and of the same rows at `1`
on the layered space satisfy `‖Φ′_U(0) - Φ′_1(0)‖ ≤ 2 L^K Θ e^Θ`, `Θ = blockSumCompareConst ι A L
α₀ β` (T. Bałaban, CMP 99 (1985), 389, (3.14)–(3.15), p. 393, at `U` and at `1`). -/
theorem exists_norm_fderiv_structureNewCoordC_sub_one_le [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
        (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ α₀ β : ℝ, 0 ≤ α₀ → 0 ≤ β → 2 * α₀ < stepCompareRadius ι A L →
        432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
        (∀ l, ‖((U l : unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹) →
        ‖fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U R (ScaledSup.toFun Z)) 0 -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) R
                (ScaledSup.toFun Z)) 0‖ ≤
          2 * (L : ℝ) ^ K * (blockSumCompareConst ι A L α₀ β *
            Real.exp (blockSumCompareConst ι A L α₀ β)) := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_structureNewCoordC_layer A L (ι := ι)
  refine ⟨r, hr, fun N K _ hN Ω R U hU α₀ β hα₀ hβ hρ hκ hUp hV ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  have hΘ0 : 0 ≤ blockSumCompareConst ι A L α₀ β := by
    simp only [blockSumCompareConst]
    positivity
  set Θ := blockSumCompareConst ι A L α₀ β with hΘ
  have hC0 : 0 ≤ 2 * (L : ℝ) ^ K * (Θ * Real.exp Θ) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun B ↦ ?_
  have hB0 : 0 ≤ 2 * (L : ℝ) ^ K * (Θ * Real.exp Θ) * ‖B‖ := by positivity
  have hBl : ∀ l, ‖ScaledSup.toFun B l‖ ≤ ‖B‖ := fun l ↦ by
    have hw : (layerCurlScaling A L K N Ω).weight l = Multiscale.layerScale L K Ω l.site :=
      inv_inv _
    have h1 : 1 ≤ Multiscale.layerScale L K Ω l.site :=
      Multiscale.one_le_layerScale (by omega) _
    have h2 := ScaledSup.weight_mul_norm_le B l
    rw [hw] at h2
    nlinarith [norm_nonneg (ScaledSup.toFun B l)]
  have key : ∀ (j : Fin (K + 1)) (c : R j) (Y : FineField ι A L N K), (∀ l, ‖Y l‖ ≤ ‖B‖) →
      ‖(towerBlockSumAverage contourFamily U j Y c.1 : A) -
          towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j Y c.1‖ ≤
        (L : ℝ) ^ K * (Θ * Real.exp Θ) * ‖B‖ := by
    intro j c Y hY
    have hc : ((L : ℝ) ^ (K - (j : ℕ))) ≠ 0 := by positivity
    have e : ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (towerBlockSumAverage contourFamily V j Y c.1 : A) =
          ((L : ℝ) ^ (K - (j : ℕ))) •
            (towerBlockSumAverageNormalized contourFamily V j Y c.1 : A) := fun V ↦ by
      rw [towerBlockSumAverageNormalized_eq_smul]
      change _ = ((L : ℝ) ^ (K - (j : ℕ))) • (((L : ℝ) ^ (K - (j : ℕ)))⁻¹ •
        (towerBlockSumAverage contourFamily V j Y c.1 : A))
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have h720 := norm_towerBlockSumAverageNormalized_sub_one_le_of_near hL hN hα₀ hβ hρ hκ hUp
      hV j.is_le Y (norm_nonneg B) hY c.1
    rw [e U, e 1, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (L : ℝ) ^ (K - (j : ℕ)) * ((L : ℝ) ^ (j : ℕ))⁻¹ ≤ (L : ℝ) ^ K := by
      have ha : (L : ℝ) ^ (K - (j : ℕ)) ≤ (L : ℝ) ^ K :=
        pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      have hb : ((L : ℝ) ^ (j : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      calc (L : ℝ) ^ (K - (j : ℕ)) * ((L : ℝ) ^ (j : ℕ))⁻¹ ≤ (L : ℝ) ^ K * 1 :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = (L : ℝ) ^ K := mul_one _
    calc (L : ℝ) ^ (K - (j : ℕ)) *
          ‖(towerBlockSumAverageNormalized contourFamily U j Y c.1 : A) -
            towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) j Y c.1‖
        ≤ (L : ℝ) ^ (K - (j : ℕ)) * (Θ * ((L : ℝ) ^ (j : ℕ))⁻¹ * Real.exp Θ * ‖B‖) :=
          mul_le_mul_of_nonneg_left h720 (by positivity)
      _ = ((L : ℝ) ^ (K - (j : ℕ)) * ((L : ℝ) ^ (j : ℕ))⁻¹) * (Θ * Real.exp Θ * ‖B‖) := by ring
      _ ≤ (L : ℝ) ^ K * (Θ * Real.exp Θ * ‖B‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (L : ℝ) ^ K * (Θ * Real.exp Θ) * ‖B‖ := by ring
  rw [sub_apply, H contourFamily N K Ω R U hU B,
    H contourFamily N K Ω R 1 (towerLoopsNear_one hr) B]
  refine (pi_norm_le_iff_of_nonneg hB0).2 fun j ↦ (pi_norm_le_iff_of_nonneg hB0).2 fun c ↦ ?_
  simp only [Pi.sub_apply]
  have hre := key j c (fun l ↦ realPart (ScaledSup.toFun B l))
    (fun l ↦ (realPart.norm_le _).trans (hBl l))
  have him := key j c (fun l ↦ imaginaryPart (ScaledSup.toFun B l))
    (fun l ↦ (imaginaryPart.norm_le _).trans (hBl l))
  have e2 : ∀ a b a' b' : A, (a + I • b) - (a' + I • b') = (a - a') + I • (b - b') :=
    fun a b a' b' ↦ by rw [smul_sub]; abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith

variable (A L) in
/-- **The Neumann lift at a background near the flat field** (AGAINST THE PRINT, FIRST: on the
finest torus with every bond of the first domain constrained, the print's operators being on `Ω₀`
with Dirichlet conditions; at the backgrounds of
`norm_towerBlockSumAverageNormalized_sub_one_le_of_near` and `TowerLoopsNear`, not the print's
regular backgrounds; the smallness `δ < 1` carries the factor `L^K` and is NOT uniform in the depth;
the first clause of T. Bałaban, CMP 102 (1985), 277, (45), p. 285, in the variable `Z = η A`, only;
the second clause `R D* H B = 0` is not proved at `U`): for `L ≥ 2` and every real basis `b` there
are `η′ ≥ 0`, `ϱ₀` (those of `exists_rightInverse_towerFlatVariationalH`) and `r > 0` such that for
every separation `ϱ ≥ ϱ₀`, volume with `2 ((2 d + 3) L + 1) ≤ L N`, depth, domain sequence, axial
order, background `U` with `TowerLoopsNear r U` and the plaquette and link bounds with `α₀`, `β`,
if `δ = 2 L^K Θ e^Θ η′ < 1`, `Θ = blockSumCompareConst ι A L α₀ β`, then with `H` the flat
variational operator, `E = (Φ′_U(0) - Φ′_1(0)) H`, `Q = retainedRowMatrix b contourFamily U …` and
`H₁` the matrix of `H` (`Q̂(1) H₁ = 1`): `Q (H₁ (Q H₁)⁻¹) = 1`, the lift of `H₁ (Q H₁)⁻¹` on the
layered space is the Neumann series `∑ₙ H (-E)ⁿ`, and its norm is at most `η′ / (1 - δ)` (the shape
of (46) at `U`, with the constant of the flat `H`). -/
theorem exists_retainedRowMatrix_mul_neumann_eq_one [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ η' ϱ₀ r : ℝ, 0 ≤ η' ∧ 0 < r ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K Mc ϱ Ω →
    ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
    ∀ α₀ β : ℝ, 0 ≤ α₀ → 0 ≤ β → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      (∀ l, ‖((U l : unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹) →
      2 * (L : ℝ) ^ K * (blockSumCompareConst ι A L α₀ β *
        Real.exp (blockSumCompareConst ι A L α₀ β)) * η' < 1 →
      let S := layerCurlScaling A L K N Ω
      let H := towerFlatVariationalH A L K N Ω o
      let P := fderiv ℂ (fun Z : ScaledSup S ↦
        structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
      let P₁ := fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω)
        (ScaledSup.toFun Z)) 0
      let E := (P - P₁).comp H
      let Q := retainedRowMatrix b contourFamily U (retainedBonds L N K Ω)
      let H₁ := LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω))
        (levelComplexBasis b K) ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ H.toLinearMap)
      Q * (H₁ * (Q * H₁)⁻¹) = 1 ∧
        HasSum (fun n ↦ H.comp ((-E) ^ n))
          (retainedLift S b (retainedBonds L N K Ω) (H₁ * (Q * H₁)⁻¹)) ∧
        ‖retainedLift S b (retainedBonds L N K Ω) (H₁ * (Q * H₁)⁻¹)‖ ≤
          η' / (1 - 2 * (L : ℝ) ^ K * (blockSumCompareConst ι A L α₀ β *
            Real.exp (blockSumCompareConst ι A L α₀ β)) * η') := by
  obtain ⟨η', ϱ₀, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  obtain ⟨r₁, hr₁, Hd⟩ := exists_norm_fderiv_structureNewCoordC_sub_one_le (ι := ι) A L hL
  obtain ⟨r₂, hr₂, Hm⟩ := exists_retainedRowMatrix_mul_toMatrix_eq_one A L (ι := ι) b
  refine ⟨η', ϱ₀, min r₁ r₂, hη', lt_min hr₁ hr₂, fun ϱ hϱ N K Mc _ hN Ω hΩ o ho ho' U hU α₀ β
    hα₀ hβ hρ hκ hUp hV hδ ↦ ?_⟩
  intro S H P P₁ E Q H₁
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le (min_le_right _ _)
  obtain ⟨hri, -, hHn⟩ := Hri ϱ hϱ N K Mc Ω hΩ o ho ho'
  set δ := 2 * (L : ℝ) ^ K * (blockSumCompareConst ι A L α₀ β *
    Real.exp (blockSumCompareConst ι A L α₀ β)) * η' with hδdef
  have hPH : P₁.comp H = ContinuousLinearMap.id ℂ _ := ContinuousLinearMap.ext fun w ↦ hri w
  have hE : ‖(P - P₁).comp H‖ ≤ δ := by
    have hd := Hd N K hN Ω (retainedBonds L N K Ω) U hU₁ α₀ β hα₀ hβ hρ hκ hUp hV
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hd hHn (norm_nonneg _) ((norm_nonneg _).trans hd))
  have hE1 : ‖(P - P₁).comp H‖ < 1 := hE.trans_lt hδ
  have hT := ContinuousLinearMap.comp_comp_ringInverse_one_add_sub_comp P₁ P H hPH hE1
  obtain ⟨hsum, hnorm⟩ :=
    ContinuousLinearMap.hasSum_and_norm_comp_ringInverse_one_add_sub_comp_le P₁ P H hE1
  set T := H.comp (Ring.inverse (1 + (P - P₁).comp H)) with hTdef
  have hTw : ∀ w, P (T w) = w := fun w ↦ by
    rw [← ContinuousLinearMap.comp_apply, hT]
    rfl
  have hQ0 := Hm contourFamily N K (retainedBonds L N K Ω) U hU₂ S T hTw
  set Mi := LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω))
    (retainedRowBasis b (retainedBonds L N K Ω))
    (Ring.inverse (1 + (P - P₁).comp H)).toLinearMap with hMi
  have hH0 : LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω))
      (levelComplexBasis b K) ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap) =
      H₁ * Mi := by
    change _ = LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω))
        (levelComplexBasis b K) ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ H.toLinearMap) *
      LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω))
        (retainedRowBasis b (retainedBonds L N K Ω))
        (Ring.inverse (1 + (P - P₁).comp H)).toLinearMap
    rw [← LinearMap.toMatrix_comp]
    rfl
  have hQM : Q * H₁ * Mi = 1 := by
    rw [Matrix.mul_assoc, ← hH0]
    exact hQ0
  have hunit : IsUnit (Q * H₁).det := Matrix.isUnit_det_of_right_inverse hQM
  have hinv : (Q * H₁)⁻¹ = Mi := Matrix.inv_eq_right_inv hQM
  have hlift : retainedLift S b (retainedBonds L N K Ω) (H₁ * (Q * H₁)⁻¹) = T := by
    rw [hinv, ← hH0]
    exact retainedLift_toMatrix S b (retainedBonds L N K Ω) T
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ hunit
  · rw [hlift]
    exact hsum
  · rw [hlift]
    exact hnorm.trans (div_le_div₀ hη' hHn (by linarith) (by linarith))

end LatticeGauge
