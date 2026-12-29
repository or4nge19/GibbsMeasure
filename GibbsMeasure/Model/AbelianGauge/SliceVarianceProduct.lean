/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceVarianceBound
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianSchatten

/-!
# The product bound for source slice transfers

The positive-law moments bound the product of the squared Schatten norms of
all rectangular source transfers, with the printed electric-mask constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain Matrix ContinuousLinearMap ExteriorAlgebra
  AffineSignedPerm Complex
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

local notation "spin" => (Fin 2 ⊕ Fin 2)

/-- The positive Gram moment bound expressed as a real Schatten norm of the
source rectangular transfer, with the same mask, shift and partition function. -/
theorem schattenNorm_varianceTransfer_pauli_boundary_pow_le
    {T : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r : ℝ} (hr : 0 < r)
    (t₀ : T) {steps : ℕ} (e : Fin (steps + 2) ≃ T)
    (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1)
    (S : Finset (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) (0 + 1)))
    (β : CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) (0 + 1) → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [∀ j : Fin 3, MeasurableSpace (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin 3, MeasurableSingletonClass (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})] :
    let Y := ∀ i : Fin 2, ZMod (m i)
    let γ : Fin 3 → Matrix spin spin ℂ :=
      fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let hev2 : ∀ σ, ev σ ^ 2 = 1 := by
      rintro (i | i) <;> fin_cases i <;> norm_num [ev]
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let hd : ∀ z, d z ∈ unitary ℂ := fun _ ↦ crossingPhase_mem_unitary hev2 _
    let data := exists_slabMatrix_boundary_magneticOp (r := r)
      τ (torusSteps m) γ w ρ mass ev 1 hr d hd
    let N := fun c : Configuration (torusSteps m) r (0 + 1) ↦
      (fockWeight d)ᴴ * slabMatrix τ (torusSteps m) γ w ρ mass ev 1 c
    let hN : ∀ i j, Measurable fun c ↦ N c i j := data.choose
    let hNC : ∀ c i j, ‖N c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev 1).choose :=
      data.choose_spec.choose
    let Modes := SlabIndex spin 2 Y ×ₗ Fin 2
    let JL := Finset {z : Modes // (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0}
    let JS := Finset {z : Modes // (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last 2}
    let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin 3)
    let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last 2)
    let M₀ : Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JS) →L[ℂ]
        Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JL) := sliceMagneticOp hr 0
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    let B := diagonal fun b ↦ if b ∈ S then (1 / 4 : ℝ) else 1 / 2
    let ξ := WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β b
    let A := sliceGaussianRoot hr B ξ (slabCharge spin ∘ embL) ∘L M₀
    A.schattenNorm (2 * (steps + 2 : ℕ)) ^ (2 * (steps + 2)) ≤
      (2 : ℝ) ^ ((S.card : ℝ) * (steps + 2) / 2) *
        ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹ *
          ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
              (slabBackground (cubicBackground m χ) t₀) c := by
  intro Y γ ev hev2 d hd data N hN hNC Modes JL JS embL embS M₀ B ξ A
  obtain ⟨κ, _, ⟨v⟩⟩ := exists_countable_hilbertBasis_slice
    (e := torusSteps m) (k := 0 + 1) (I := JS) hr
  have hB : B.PosDef := Matrix.PosDef.diagonal fun b ↦ by
    split_ifs <;> norm_num
  have hnorm := norm_tsum_inner_sliceGaussianRoot_comp_sliceMagneticOp_pow_eq
    (X := Y) (ι := Fin 2) (e := torusSteps m) (r := r) (k := 0) (I := JL) (J := JS)
    hr hB ξ (slabCharge spin ∘ embL) 0
    (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j)) v
    (N := steps + 2) (by omega)
  have hb := norm_varianceTrace_pauli_boundary_le
    τ m hr t₀ e he χ w hw0 hwl ρ mass hρ S β v
  dsimp only at hb
  dsimp only [A, M₀, B, ξ, embS, embL, JS, JL, Modes, hN, hNC, N, data,
    hd, d, hev2, ev, γ, Y] at hnorm ⊢
  with_reducible_and_instances
    exact hnorm.symm.le.trans hb

/-- The product estimate in QED3/QED3.tex, edition 31a47c5:3208–3210, for the
actual transfers from site-crossing to link-crossing modes. Each mask and shift
is independent; the normalized Gaussian root includes the gauge-volume factor.

Verbatim source:
```tex
 \prod_j\|T_j\|_{2n_1}^2
 \le 2^{\frac12\sum_j|S_j|}(2\pi)^{-|T|}Z_T[1].
``` -/
theorem prod_schattenNorm_varianceTransfer_pauli_boundary_le
    {T : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r : ℝ} (hr : 0 < r)
    (t₀ : T) {steps : ℕ} (e : Fin (steps + 2) ≃ T)
    (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1)
    (S : Fin (steps + 2) → Finset (CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) (0 + 1)))
    (β : Fin (steps + 2) → CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) (0 + 1) → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [∀ j : Fin 3, MeasurableSpace (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin 3, MeasurableSingletonClass (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})] :
    let Y := ∀ i : Fin 2, ZMod (m i)
    let γ : Fin 3 → Matrix spin spin ℂ :=
      fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let hev2 : ∀ σ, ev σ ^ 2 = 1 := by
      rintro (i | i) <;> fin_cases i <;> norm_num [ev]
    let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex z).1).2 : ℂ)
    let hd : ∀ z, d z ∈ unitary ℂ := fun _ ↦ crossingPhase_mem_unitary hev2 _
    let data := exists_slabMatrix_boundary_magneticOp (r := r)
      τ (torusSteps m) γ w ρ mass ev 1 hr d hd
    let N := fun c : Configuration (torusSteps m) r (0 + 1) ↦
      (fockWeight d)ᴴ * slabMatrix τ (torusSteps m) γ w ρ mass ev 1 c
    let hN : ∀ i j, Measurable fun c ↦ N c i j := data.choose
    let hNC : ∀ c i j, ‖N c i j‖ ≤
        (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev 1).choose :=
      data.choose_spec.choose
    let Modes := SlabIndex spin 2 Y ×ₗ Fin 2
    let JL := Finset {z : Modes // (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0}
    let JS := Finset {z : Modes // (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last 2}
    let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin 3)
    let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last 2)
    let M₀ : Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JS) →L[ℂ]
        Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JL) := sliceMagneticOp hr 0
      (fun i j ↦ hN (embL i) (embS j)) (fun c i j ↦ hNC c (embL i) (embS j))
    let B := fun j ↦ diagonal fun b ↦ if b ∈ S j then (1 / 4 : ℝ) else 1 / 2
    let ξ := fun j ↦ WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * β j b
    let A := fun j ↦ sliceGaussianRoot hr (B j) (ξ j) (slabCharge spin ∘ embL) ∘L M₀
    ∏ j, (A j).schattenNorm (2 * (steps + 2 : ℕ)) ^ 2 ≤
      (2 : ℝ) ^ ((∑ j, (S j).card : ℕ) / 2 : ℝ) *
        ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹ *
          ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
              (slabBackground (cubicBackground m χ) t₀) c := by
  intro Y γ ev hev2 d hd data N hN hNC Modes JL JS embL embS M₀ B ξ A
  let Z := ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
      (slabBackground (cubicBackground m χ) t₀) c
  let K := ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹
  let C := fun j ↦ (2 : ℝ) ^ ((S j).card / 2 : ℝ)
  have hZ : 0 ≤ Z := integral_nonneg fun c ↦
    photonFermionWeight_nonneg _ _ _ _ _ _ c
  have hK : 0 ≤ K := inv_nonneg.2 (pow_nonneg Real.two_pi_pos.le _)
  have hC (j) : 0 ≤ C j := Real.rpow_nonneg (by norm_num) _
  have hmoment (j : Fin (steps + 2)) :
      (A j).schattenNorm (2 * (steps + 2 : ℕ)) ^ (2 * (steps + 2)) ≤
        C j ^ (steps + 2) * (K * Z) := by
    have hb : (A j).schattenNorm (2 * (steps + 2 : ℕ)) ^ (2 * (steps + 2)) ≤
        (2 : ℝ) ^ (((S j).card : ℝ) * (steps + 2) / 2) * K * Z :=
      schattenNorm_varianceTransfer_pauli_boundary_pow_le
        τ m hr t₀ e he χ w hw0 hwl ρ mass hρ (S j) (β j)
    have hp : (2 : ℝ) ^ (((S j).card : ℝ) * (steps + 2) / 2) =
        C j ^ (steps + 2) := by
      dsimp only [C]
      rw [← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring
    exact hb.trans_eq ((congrArg (fun c : ℝ ↦ c * K * Z) hp).trans (mul_assoc _ _ _))
  have hconstant : (∏ j, C j) = (2 : ℝ) ^ ((∑ j, (S j).card : ℕ) / 2 : ℝ) := by
    rw [← Real.rpow_sum_of_pos (by norm_num), ← Finset.sum_div, ← Nat.cast_sum]
  have hprod : ∏ j, (A j).schattenNorm (2 * (steps + 2 : ℕ)) ^ 2 ≤ (∏ j, C j) * (K * Z) := by
    refine (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hC j) (mul_nonneg hK hZ))
      (by omega : steps + 2 ≠ 0)).1 ?_
    calc
      _ = ∏ j, (A j).schattenNorm (2 * (steps + 2 : ℕ)) ^ (2 * (steps + 2)) := by
        rw [← Finset.prod_pow]
        simp only [← pow_mul]
      _ ≤ ∏ j, (C j ^ (steps + 2) * (K * Z)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg _)
          (fun j _ ↦ hmoment j)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        simp only [mul_pow]
  simpa only [hconstant, mul_assoc] using hprod

end AbelianGauge
