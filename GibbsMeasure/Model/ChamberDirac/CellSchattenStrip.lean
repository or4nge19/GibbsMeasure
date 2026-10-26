/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellSchatten

/-!
# Uniform Schatten bounds for the unit-cell inverse on a complex strip

The comparison inverse `(N 𝒟 + 1)⁻¹` has a uniformly bounded fourth Schatten power in
dimensions at most three. The resolvent identity transfers this bound to
`cellOperator pN γ w ρ μ b` throughout a complex strip, with constants independent of the fine
mesh and the real momentum. The mass and block penalty range over fixed bounded intervals.

The power mean inequality then gives every order `0 < p ≤ 4`, with the mesh factor `τ^(4-p)`.
This proves [TP1, eq:term-Bloch-Schatten] for the actual unit-cell inverse, with uniform constants.

## References

* *Terminal measure and pressure*, Proposition 4.2, eq:term-Bloch-Schatten.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- At real momentum, the difference from `N 𝒟 + 1` consists of a scalar mass shift and a
multiple of an orthogonal projection. -/
theorem l2_opNorm_cellOperator_sub_comparison_le
    (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ μ b : ℝ)
    (p : Fin (n + 1) → ℝ) :
    ‖cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ)) -
        ((N : ℂ) • chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i)
          (constantLink fun ν ↦ p ν / N) + 1)‖ ≤ |μ - 1| + |b| := by
  rw [cellOperator_ofReal]
  set P := blockMean (s := s) (fun _ ↦ ()) (cellPhaseCircle N p)
  have hP : ‖P‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_of_mul_self
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _)
  have heq : (N : ℂ) • chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i)
        (constantLink fun ν ↦ p ν / N) + (μ : ℂ) • 1 + (b : ℂ) • P -
      ((N : ℂ) • chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i)
        (constantLink fun ν ↦ p ν / N) + 1) = ((μ - 1 : ℝ) : ℂ) • 1 + (b : ℂ) • P := by
    push_cast
    simp only [sub_smul, one_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) l2_opNorm_one_le)
    (mul_le_of_le_one_right (abs_nonneg _) hP)

/-- In dimensions at most three the fourth Schatten power of the unit-cell inverse is uniformly
bounded on a complex strip. The constants depend on the Clifford matrices, weights, Wilson
parameter and parameter intervals, and are independent of `N`, the real momentum and the shifted
coordinate. In TP1 the mass ceiling is `muMax = 1`. -/
theorem exists_schattenNorm_four_inv_cellOperator_strip_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (t : ℝ), |t| ≤ g →
      IsUnit (cellOperator pN γ w ρ μ b
        (update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I))) ∧
      LinearMap.schattenNorm (𝕜 := ℂ)
        (E := EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
        (F := EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
        (toEuclideanLin (cellOperator pN γ w ρ μ b
          (update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I)))⁻¹) 4 ^ 4 ≤ K := by
  obtain ⟨KS, hKS⟩ := exists_schattenNorm_four_inv_cellComparison_le hγ hγγ hw hρ hw0 hn
  obtain ⟨KI, hKI, g, hg, hg1, hstrip⟩ :=
    exists_isUnit_cellOperator_strip (γ := γ) (w := w) (ρ := ρ) (bu := bu) hγ hγγ hw hρ hw0 hbl
  let c := 2 * hopBound γ w ρ + 4 * Real.exp 1 * max bu 0 + |muMax| + 1 + max bu 0
  have hc : 0 ≤ c := by
    have := hopBound_nonneg γ w ρ
    positivity
  let a := 1 + c * (2 * KI)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a ^ 4 * (max KS 0 + 1), by positivity, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν t ht
  let T := cellOperator pN γ w ρ μ b
    (update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I))
  let S := (N : ℂ) • chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i)
    (constantLink fun ν ↦ p ν / N) + 1
  obtain ⟨hT, hTI⟩ := hstrip N pN hp p μ b hμ hb hb' ν t ht
  obtain ⟨hS, hSI⟩ := hKS N pN hp p
  have hb0 : 0 ≤ b := hbl.le.trans hb
  have ht1 : |t| ≤ 1 := ht.trans hg1
  have hh := hopBound_nonneg γ w ρ
  have hdiff : ‖T - S‖ ≤ c := by
    have hshift := l2_opNorm_cellOperator_update_sub_le pN γ w ρ μ b hb0 p ν t
      (ht.trans hg1)
    have hreal := l2_opNorm_cellOperator_sub_comparison_le pN γ w ρ μ b p
    have hmass : |μ - 1| ≤ |muMax| + 1 :=
      (abs_sub μ 1).trans (by rw [abs_of_nonneg hμ, abs_one]; linarith [le_abs_self muMax])
    have hbmax : b ≤ max bu 0 := hb'.trans (le_max_left _ _)
    have hshift' : ‖T - cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ))‖ ≤
        2 * hopBound γ w ρ + 4 * Real.exp 1 * max bu 0 := by
      refine hshift.trans ?_
      calc (2 * hopBound γ w ρ + 4 * Real.exp 1 * b) * |t|
          ≤ (2 * hopBound γ w ρ + 4 * Real.exp 1 * max bu 0) * 1 := by gcongr
        _ = _ := mul_one _
    have hreal' : ‖cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ)) - S‖ ≤
        |muMax| + 1 + max bu 0 := by
      refine hreal.trans ?_
      rw [abs_of_nonneg hb0]
      exact add_le_add hmass hbmax
    exact (norm_sub_le_norm_sub_add_norm_sub T _ S).trans
      ((add_le_add hshift' hreal').trans_eq (by dsimp [c]; ring))
  have hTT : toEuclideanLin T * toEuclideanLin T⁻¹ = 1 := by
    rw [← toEuclideanLin_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hT),
      toEuclideanLin_one]
  have hSS : toEuclideanLin S⁻¹ * toEuclideanLin S = 1 := by
    rw [← toEuclideanLin_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hS),
      toEuclideanLin_one]
  have hcomp := LinearMap.schattenNorm_le_of_mul_eq_one (by norm_num : (0 : ℝ) < 4) hTT hSS
  rw [← map_sub, norm_toContinuousLinearMap_toEuclideanLin,
    norm_toContinuousLinearMap_toEuclideanLin] at hcomp
  have hbound : (toEuclideanLin T⁻¹).schattenNorm 4 ≤ a * (toEuclideanLin S⁻¹).schattenNorm 4 :=
    hcomp.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul hdiff hTI (norm_nonneg _) hc))
      (LinearMap.schattenNorm_nonneg _))
  refine ⟨hT, (pow_le_pow_left₀ (LinearMap.schattenNorm_nonneg _) hbound 4).trans ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hSI.trans (by linarith [le_max_left KS 0])) (by positivity)

/-- The mesh-scaled Schatten powers of the unit-cell inverse are uniformly bounded for all
`0 < p ≤ 4` on one complex strip. This includes the orders `1 ≤ p ≤ 4` of TP1. -/
theorem exists_schattenNorm_inv_cellOperator_strip_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (t : ℝ), |t| ≤ g →
      IsUnit (cellOperator pN γ w ρ μ b
        (update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I))) ∧
      ∀ q : ℝ, 0 < q → q ≤ 4 → (N : ℝ)⁻¹ ^ (4 - q) *
        LinearMap.schattenNorm (𝕜 := ℂ)
          (E := EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
          (F := EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
          (toEuclideanLin (cellOperator pN γ w ρ μ b
            (update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I)))⁻¹) q ^ q ≤ K := by
  obtain ⟨K4, hK4, g, hg, hg1, hstrip⟩ :=
    exists_schattenNorm_four_inv_cellOperator_strip_le (bu := bu)
      hγ hγγ hw hρ hw0 hn hbl muMax
  let C := max ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) * Fintype.card s) 1
  have hC : 1 ≤ C := le_max_right _ _
  have hK : 1 ≤ max K4 1 := le_max_right _ _
  refine ⟨C * max K4 1, by positivity, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν t ht
  obtain ⟨hT, hG⟩ := hstrip N pN hp p μ b hμ hμ' hb hb' ν t ht
  refine ⟨hT, fun q hq hq4 ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le (n := N)
  have hdim : (Module.finrank ℂ
      (EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)) : ℝ)
      ≤ C * (N : ℝ) ^ (4 : ℝ) := by
    have hpow : (N : ℝ) ^ (n + 1) ≤ (N : ℝ) ^ 4 :=
      pow_le_pow_right₀ hN1 (by omega)
    have h := mul_le_mul (le_max_left
      ((Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) * Fintype.card s) 1)
      hpow (by positivity) (by positivity)
    simpa only [C, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, Nat.cast_mul, Nat.cast_pow, Real.rpow_ofNat,
      mul_assoc, mul_comm, mul_left_comm] using h
  have hG' := LinearMap.schattenNorm_rpow_le_of_finrank_le _ hq hq4 hC hK hN0.le hdim
    (by simpa only [Real.rpow_ofNat] using hG.trans (le_max_left K4 1))
  rw [Real.inv_rpow hN0.le, ← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hN0 _)).2 hG'

end AffineSignedPerm
