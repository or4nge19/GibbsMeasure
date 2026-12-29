/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepOnto
public import GibbsMeasure.Model.LatticeGauge.TowerFaceInverse
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeAverageOnto
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCentraliser
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverseBound

/-!
# A right inverse of the block-sum step, bounded in `ℓ²` uniformly in the volume

The step `Q^B(W) = q(W) - D(W̄) Λ(W)` of the block-sum averages (T. Bałaban, CMP 99 (1985), 389,
(3.15), at the carrier's averaging `contourFamily`) has the face right inverse `r_W = F D⁻¹` of the
root step `q(W)` (`stepFaceInverse`) as a right inverse: `r_W B` lives on the face links, a face
link leaves its block, and the contour potential `Λ(W) Y (z)` reads `Y` only on the links with both
ends in the block `z` (`stepContourPotential_congr`), so `Λ(W) r_W = 0` and `Q^B(W) r_W = 1`.

* `stepContourPotential_stepFaceInverse`: `Λ(V) r_W B = 0` at every pair of backgrounds;
* `stepBlockSumAverage_stepFaceInverse`: `Q^B(W) r_W B = B` for `θ = C a₀ < 1`;
* `sum_dotProduct_equivFun_stepFaceInverse_le`: in the coordinates of a basis `b` orthonormal for
  a cyclic `τ`, `∑_l |r_W B l|² ≤ L^{d-1} ‖τ‖ γ (1 - θ)⁻² ∑_c |B c|²`, `γ = ∑_a ‖b_a‖²`: a coarse
  link has `L^{d-1}` face links, the transports are isometries of `|·|`, `‖D_c⁻¹‖ ≤ (1 - θ)⁻¹`;
* `exists_rightInverse_blockSumStepMatrix_uniform`: there are `κ₁ > 0` and `ρ`, depending on `d`,
  `L`, `A`, `τ`, `b` only, such that on every tower with `2 ((2d + 3) L + 1) ≤ L N` and
  `2 R < L N` (`R = stepFrameRadius`), at every `U` with plaquettes within `α₀ L^{-2K}` of `1`,
  `0 ≤ α₀ ≤ κ₁`, every step matrix `q_s`, `s < K`, has a right inverse `R` with
  `|R y|² ≤ ρ |y|²`: `ρ = 4 L^{d-1} ‖τ‖ γ`, independent of `N`, `K`, `s` and `U`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] [Nonempty ι] in
/-- **A face link leaves its block**: on a coarse torus of side `N ≥ 2`, the end of a link at the
top offset of its block along its direction lies in the next block. -/
theorem torusBlockIndex_add_single_ne_of_face (hN : 2 ≤ N) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hface : torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1) :
    torusBlockIndex L N (l.site + Pi.single l.dir 1) ≠ torusBlockIndex L N l.site := by
  rw [torusBlockIndex_add_single, ite_eq_left (val_mod_eq_of_torusBlockOffset_eq hface)]
  intro h
  exact zmod_one_ne_zero hN
    (by simpa only [Pi.add_apply, Pi.single_eq_same, add_eq_left] using congrFun h l.dir)

/-- **The contour potential of the face right inverse vanishes**: `Λ(V) r_W B = 0` at every pair
of backgrounds `V`, `W`, on a coarse torus of side `N ≥ 2`: `r_W B` vanishes off the face links,
and `Λ(V)` on the block `z` reads only the links with both ends in `z`. -/
theorem stepContourPotential_stepFaceInverse (hN : 2 ≤ N)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (V W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    stepContourPotential F L N V (stepFaceInverse L N W B) = 0 := by
  funext z
  have h : stepContourPotential F L N V (stepFaceInverse L N W B) z =
      stepContourPotential F L N V 0 z := by
    refine stepContourPotential_congr hF V fun l h1 h2 ↦ ?_
    by_cases hface : torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1
    · exact absurd (h2.trans h1.symm) (torusBlockIndex_add_single_ne_of_face hN hface)
    · rw [stepFaceInverse_apply_of_not_face W B hface, Pi.zero_apply]
  rw [h, map_zero]

/-- **The face right inverse is a right inverse of the block-sum step**: on a coarse torus of
side `N ≥ 3` with `2 R < L N`, at every background `W` whose plaquettes are within
`a₀ < stepCompareRadius` of `1` with `θ = C a₀ < 1`, `Q^B(W) r_W B = B`. -/
theorem stepBlockSumAverage_stepFaceInverse (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : stepOntoConst ι A L * a₀ < 1) (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    stepBlockSumAverage F W (stepFaceInverse L N W B) = B := by
  rw [stepBlockSumAverage_apply, stepAverageDeriv_stepFaceInverse hN hN3 W ha₀ ha₀ρ hW hθ B,
    stepContourPotential_stepFaceInverse (by omega : 2 ≤ N) hF, map_zero, sub_zero]

/-- **The face right inverse in `ℓ²`**: for a basis `b` orthonormal for a cyclic `τ`, on a coarse
torus of side `N ≥ 3` with `2 R < L N`, at every background `W` whose plaquettes are within
`a₀ < stepCompareRadius` of `1` with `θ = C a₀ < 1`,
`∑_l |r_W B l|² ≤ L^{d-1} (‖τ‖ γ (1 - θ)⁻²) ∑_c |B c|²`, `γ = ∑_a ‖b_a‖²`, `|·|` the coordinate
norm of `b`. -/
theorem sum_dotProduct_equivFun_stepFaceInverse_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : stepOntoConst ι A L * a₀ < 1) (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    ∑ l, b.equivFun (stepFaceInverse L N W B l) ⬝ᵥ b.equivFun (stepFaceInverse L N W B l) ≤
      (L : ℝ) ^ (Fintype.card ι - 1) * (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
        ((1 - stepOntoConst ι A L * a₀)⁻¹) ^ 2) * ∑ c, b.equivFun (B c) ⬝ᵥ b.equivFun (B c) := by
  set B' := fun c ↦ Ring.inverse (stepFaceBlock L N W c) (B c) with hB'
  have hnn : ∀ v : κ → ℝ, 0 ≤ v ⬝ᵥ v := fun v ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hγ0 : 0 ≤ ∑ a, ‖(b a : A)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpt (l : LatticeLink (ι → ZMod (L * N)) ι) :
      b.equivFun (stepFaceInverse L N W B l) ⬝ᵥ b.equivFun (stepFaceInverse L N W B l) ≤
        ‖faceFieldC L N (fun c ↦ ((b.equivFun (B' c) ⬝ᵥ b.equivFun (B' c) : ℝ) : ℂ)) l‖ := by
    simp only [stepFaceInverse, frameFaceField, faceFieldC]
    split_ifs
    · rw [Complex.norm_real, dotProduct_equivFun_unitaryConjLinear hτ hb]
      exact Real.le_norm_self _
    · simp
  have hc (c : LatticeLink (ι → ZMod N) ι) : b.equivFun (B' c) ⬝ᵥ b.equivFun (B' c) ≤
      ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * ((1 - stepOntoConst ι A L * a₀)⁻¹) ^ 2 *
        (b.equivFun (B c) ⬝ᵥ b.equivFun (B c)) := by
    have h1 := dotProduct_equivFun_le_norm_sq b hb (B' c)
    have h2 : ‖B' c‖ ≤ (1 - stepOntoConst ι A L * a₀)⁻¹ * ‖B c‖ :=
      ((Ring.inverse (stepFaceBlock L N W c)).le_opNorm (B c)).trans
        (mul_le_mul_of_nonneg_right
          (isUnit_and_norm_ringInverse_stepFaceBlock_le hN hN3 W c ha₀ ha₀ρ (fun p _ ↦ hW p)
            hθ).2 (norm_nonneg _))
    have h2' : ‖((B' c : selfAdjoint A) : A)‖ ≤
        (1 - stepOntoConst ι A L * a₀)⁻¹ * ‖((B c : selfAdjoint A) : A)‖ := h2
    have h3 := norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (B c)
    have h4 : ‖((B' c : selfAdjoint A) : A)‖ ^ 2 ≤
        ((1 - stepOntoConst ι A L * a₀)⁻¹) ^ 2 * ‖((B c : selfAdjoint A) : A)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2' 2
    calc b.equivFun (B' c) ⬝ᵥ b.equivFun (B' c) ≤ ‖τ‖ * ‖((B' c : selfAdjoint A) : A)‖ ^ 2 := h1
      _ ≤ ‖τ‖ * (((1 - stepOntoConst ι A L * a₀)⁻¹) ^ 2 *
          ((∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun (B c) ⬝ᵥ b.equivFun (B c)))) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
          (norm_nonneg _)
      _ = _ := by ring
  calc ∑ l, b.equivFun (stepFaceInverse L N W B l) ⬝ᵥ b.equivFun (stepFaceInverse L N W B l)
      ≤ ∑ l, ‖faceFieldC L N (fun c ↦ ((b.equivFun (B' c) ⬝ᵥ b.equivFun (B' c) : ℝ) : ℂ)) l‖ :=
        sum_le_sum fun l _ ↦ hpt l
    _ ≤ (L : ℝ) ^ (Fintype.card ι - 1) *
          ∑ c, ‖((b.equivFun (B' c) ⬝ᵥ b.equivFun (B' c) : ℝ) : ℂ)‖ := sum_norm_faceFieldC_le _
    _ ≤ _ := by
        rw [mul_assoc ((L : ℝ) ^ (Fintype.card ι - 1))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_sum]
        refine sum_le_sum fun c _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hnn _)]
        exact hc c

end Step

section Tower

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [NeZero L] in
/-- Transport along an equality of levels and back is the identity. -/
theorem levelCast_levelCast {N m n : ℕ} (h : m = n) (h' : n = m)
    (Y : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A) :
    levelCast ι A L N h (levelCast ι A L N h' Y) = Y := by
  subst h
  rfl

/-- **The steps of the block-sum tower have right inverses bounded in `ℓ²` uniformly**: for
`L ≥ 2` and a basis `b` orthonormal for a cyclic `τ` there are `κ₁ > 0` and `ρ ≥ 0`, depending on
`d`, `L`, `A`, `τ`, `b` only, such that on every tower with `2 ((2d + 3) L + 1) ≤ L N` and
`2 R < L N` (`R = stepFrameRadius ι L`), at every `U` whose plaquettes are within `α₀ L^{-2K}` of
`1` with `0 ≤ α₀ ≤ κ₁`, every step matrix `q_s = blockSumStepMatrix b U s`, `s < K`, has a right
inverse `R` with `|R y|² ≤ ρ |y|²` (the face right inverse `r_W` of `q(W)` at the averaged field
`W` of the level, `stepBlockSumAverage_stepFaceInverse`). -/
theorem exists_rightInverse_blockSumStepMatrix_uniform (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₁ > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * stepFrameRadius ι L < L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ →
      α₀ ≤ κ₁ → (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ s < K, ∃ R : Matrix (levelCoordIndex ι κ L N (K - s))
        (levelCoordIndex ι κ L N (K - (s + 1))) ℝ,
        blockSumStepMatrix b U s * R = 1 ∧ ∀ y, (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ ρ * (y ⬝ᵥ y) := by
  set C := stepOntoConst ι A L with hCdef
  have hC : 0 ≤ C := stepOntoConst_nonneg (ι := ι) (A := A) L
  have hρc : 0 < stepCompareRadius ι A L := stepCompareRadius_pos L
  set γ := ∑ a, ‖(b a : A)‖ ^ 2 with hγ
  have hγ0 : 0 ≤ γ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set c₀ : ℝ := 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  refine ⟨min (min (stepCompareRadius ι A L / 4) (1 / (4 * (C + 1)))) (1 / (3 * c₀)),
    lt_min (lt_min (div_pos hρc (by norm_num)) (by positivity)) (by positivity),
    (L : ℝ) ^ (Fintype.card ι - 1) * (‖τ‖ * γ * 4),
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (norm_nonneg _) hγ0) (by norm_num)),
    fun N K _ hN hNR U α₀ hα₀ hκ hU s hs ↦ ?_⟩
  have hκ1 : α₀ ≤ stepCompareRadius ι A L / 4 :=
    hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ2 : α₀ * (4 * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hκ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκ3 : c₀ * α₀ ≤ 1 / 3 := by
    have h := (le_div_iff₀ (by positivity)).1 (hκ.trans (min_le_right _ _))
    linarith
  have hρ' : 2 * α₀ < stepCompareRadius ι A L := by linarith
  have hθ2 : C * (2 * α₀) ≤ 1 / 2 := by nlinarith
  have hθ : C * (2 * α₀) < 1 := by linarith
  have hinv : (1 - C * (2 * α₀))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : ((1 - C * (2 * α₀))⁻¹) ^ 2 ≤ 4 := by
    have h0 : 0 ≤ (1 - C * (2 * α₀))⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [mul_le_mul hinv hinv h0 (by norm_num : (0 : ℝ) ≤ 2)]
  -- the plaquettes of every level are within `2 α₀` of `1`
  have hpl2 : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        2 * α₀ := fun j hj p ↦ by
    refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ3 hU hj p).trans ?_
    have h1 : (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_right₀ hLR (Nat.sub_le K j)
    have h2 : 0 ≤ (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ := by positivity
    nlinarith [mul_le_mul h1 h1 h2 zero_le_one]
  -- the volume conditions at the level
  have hL1 := NeZero.pos L
  have hR : 12 * L + 8 ≤ 2 * stepFrameRadius ι L := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    simp only [stepFrameRadius]
    nlinarith
  have hN12 : 12 < N := by
    by_contra h
    have : L * N ≤ L * 12 := Nat.mul_le_mul_left L (by omega)
    omega
  have hsize : N ≤ towerSize L N (K - (s + 1)) := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL1 _)
  have hNn : 2 * stepFrameRadius ι L < L * towerSize L N (K - (s + 1)) :=
    hNR.trans_le (Nat.mul_le_mul_left L hsize)
  have hN3 : 3 ≤ towerSize L N (K - (s + 1)) := by omega
  have : NeZero (towerSize L N (K - (s + 1))) := ⟨by omega⟩
  have hW := hpl2 (K - (s + 1) + 1) (by omega)
  -- the right inverse
  let f := (levelCast ι A L N (show K - (s + 1) + 1 = K - s by omega)).toLinearMap ∘ₗ
    (stepFaceInverseCLM L (towerSize L N (K - (s + 1)))
      (levelFieldN A L N K U (K - (s + 1) + 1))).toLinearMap
  refine ⟨LinearMap.toMatrix (levelBasis b (K - (s + 1))) (levelBasis b (K - s)) f, ?_,
    fun y ↦ ?_⟩
  · rw [blockSumStepMatrix, dite_eq_left hs, ← LinearMap.toMatrix_comp]
    refine (congrArg (LinearMap.toMatrix (levelBasis (L := L) (N := N) b (K - (s + 1)))
      (levelBasis (L := L) (N := N) b (K - (s + 1)))) (LinearMap.ext fun B ↦ ?_)).trans
        (LinearMap.toMatrix_id _)
    exact (congrArg (stepBlockSumAverage (L := L) (M := towerSize L N (K - (s + 1))) contourFamily
      (levelFieldN A L N K U (K - (s + 1) + 1)))
      (levelCast_levelCast (show K - s = K - (s + 1) + 1 by omega)
        (show K - (s + 1) + 1 = K - s by omega) _)).trans
      (stepBlockSumAverage_stepFaceInverse hNn hN3 isContourChoice_contourFamily _
        (by linarith) hρ' hW hθ B)
  · refine toMatrix_levelBasis_mulVec_dotProduct_le b f (fun Y ↦ ?_) y
    refine (le_of_eq (sum_dotProduct_equivFun_levelCast b
      (show K - (s + 1) + 1 = K - s by omega)
      (stepFaceInverse L (towerSize L N (K - (s + 1))) (levelFieldN A L N K U (K - (s + 1) + 1))
        Y))).trans ?_
    refine (sum_dotProduct_equivFun_stepFaceInverse_le hτ hb hNn hN3 _ (by linarith) hρ' hW
      hθ Y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (mul_nonneg (norm_nonneg _) hγ0)) (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _))

section Witness

open scoped Matrix.Norms.L2Operator

/-- **Witness**: in one dimension (no plaquettes), on the towers `(ℤ/2^K N)¹`, `N ≥ 17`, for
`U(2)` with the trace `re tr` and the Hermitian coordinates, there is one `ρ` such that at every
field `U` every step matrix `q_s` of the block-sum tower has a right inverse `R` with
`|R y|² ≤ ρ |y|²`. -/
theorem exists_rightInverse_blockSumStepMatrix_fin_one : ∃ ρ : ℝ, ∀ (N : ℕ) [NeZero N],
    17 ≤ N → ∀ (K : ℕ) (U : LatticeLink (Fin 1 → ZMod (towerSize 2 N K)) (Fin 1) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) (s : ℕ), s < K →
    ∃ R : Matrix (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 N (K - s))
      (levelCoordIndex (Fin 1) (Fin 2 × Fin 2) 2 N (K - (s + 1))) ℝ,
      blockSumStepMatrix (Matrix.hermitianBasis (n := Fin 2)) U s * R = 1 ∧
        ∀ y, (R *ᵥ y) ⬝ᵥ (R *ᵥ y) ≤ ρ * (y ⬝ᵥ y) := by
  obtain ⟨κ₁, hκ₁, ρ, -, H⟩ := exists_rightInverse_blockSumStepMatrix_uniform (ι := Fin 1)
    (L := 2) le_rfl (τ := reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
    (b := Matrix.hermitianBasis (n := Fin 2)) (reTrace_hermitianBasis_mul (Fin 2))
  refine ⟨ρ, fun N _ hN K U s hs ↦ H N K (by simp only [Fintype.card_fin]; omega)
    (by simp only [stepFrameRadius, Fintype.card_fin]; omega) U 0 le_rfl hκ₁.le
    (fun p ↦ absurd p.dir1_lt_dir2 (by
      rw [Subsingleton.elim p.dir1 p.dir2]
      exact lt_irrefl _)) s hs⟩

end Witness

end Tower

end LatticeGauge

/-- info:
'LatticeGauge.torusBlockIndex_add_single_ne_of_face' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockIndex_add_single_ne_of_face

/-- info:
'LatticeGauge.stepContourPotential_stepFaceInverse' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepContourPotential_stepFaceInverse

/-- info:
'LatticeGauge.stepBlockSumAverage_stepFaceInverse' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumAverage_stepFaceInverse

/-- info:
'LatticeGauge.sum_dotProduct_equivFun_stepFaceInverse_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_dotProduct_equivFun_stepFaceInverse_le

/-- info:
'LatticeGauge.levelCast_levelCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelCast_levelCast

/-- info:
'LatticeGauge.exists_rightInverse_blockSumStepMatrix_uniform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_rightInverse_blockSumStepMatrix_uniform

/-- info:
'LatticeGauge.exists_rightInverse_blockSumStepMatrix_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_rightInverse_blockSumStepMatrix_fin_one
