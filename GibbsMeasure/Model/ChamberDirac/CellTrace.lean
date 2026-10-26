/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellSchattenStrip
public import GibbsMeasure.Model.ChamberDirac.BlockMeanSchatten
public import GibbsMeasure.Mathlib.Analysis.Matrix.CexpCurveTrace
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetDerivBound

/-!
# Uniform traces of unit-cell resolvent chains

The hopping derivatives carry powers of the fine mesh. The block derivatives have uniformly
bounded trace norm because the initial block mean factors through the coarse spin space.
Schatten Hölder and telescoping then bound every resolvent chain of total derivative order four
on one complex strip, independently of the mesh. These are the five traces in the fourth
log-determinant derivative in TP1, Proposition 4.2.

`exists_norm_iteratedDeriv_logDeriv_det_cellOperator_le` bounds the third derivative of
`logDeriv (det ∘ A)` on that strip. The matrix logarithmic derivative formula identifies it with
the fourth derivative of every valid local logarithm, without imposing a global branch.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- The block curve's trace norm depends on spin dimension, not the number of fine sites. -/
theorem traceNorm_cellBlockCurve_le (p : Fin (n + 1) → ℝ) (ν : Fin (n + 1))
    (z : ℂ) (hz : |z.im| ≤ 1) (j : ℕ) :
    traceNorm (cexpCurve (-cellBlockRate (s := s) N ν) (cellBlockRate N ν)
      (cellBlockCoeff N (fun μ ↦ (p μ : ℂ)) ν) j z) ≤
      2 ^ j * Real.exp 2 * Fintype.card s := by
  set lam := cellBlockRate (s := s) N ν
  have hlam : ‖lam‖ ≤ 1 := norm_cellBlockRate_le ν
  have hC : traceNorm (cellBlockCoeff (s := s) N (fun μ ↦ (p μ : ℂ)) ν) ≤
      Fintype.card s := by
    rw [cellBlockCoeff_ofReal]
    simpa using traceNorm_blockMean_le (s := s) (fun _ ↦ ()) (cellPhaseCircle N (update p ν 0))
  have h := traceNorm_cexpCurve_le_of_re_eq_zero (-lam) lam
    (fun i ↦ by simp [lam, re_cellBlockRate]) (re_cellBlockRate ν)
    (cellBlockCoeff (s := s) N (fun μ ↦ (p μ : ℂ)) ν) j z
  rw [norm_neg] at h
  refine h.trans ?_
  have hrate : ‖lam‖ + ‖lam‖ ≤ 2 := by linarith
  have hexp : (‖lam‖ + ‖lam‖) * |z.im| ≤ 2 := by
    calc _ ≤ 2 * 1 := mul_le_mul hrate hz (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hrate j)
      (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity))
    hC (traceNorm_nonneg _) (by positivity)

/-- All resolvent chains of total derivative order four have a uniform trace bound on one
complex strip. The bound is independent of the fine mesh and real momentum. -/
theorem exists_norm_trace_cellOperatorDeriv_prod_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (t : ℝ), |t| ≤ g →
      let P := update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I)
      let G := (cellOperator pN γ w ρ μ b P)⁻¹
      IsUnit (cellOperator pN γ w ρ μ b P) ∧ ∀ (k : ℕ), k < 4 →
        ∀ (j : Fin (k + 1) → ℕ), (∀ i, 0 < j i) → (∑ i, j i) = 4 →
        ‖(List.ofFn fun i ↦ G * cellOperatorDeriv pN γ w ρ b ν (j i) P).prod.trace‖ ≤ K := by
  obtain ⟨KS, hKS, g, hg, hg1, hstrip⟩ :=
    exists_schattenNorm_inv_cellOperator_strip_le (bu := bu) hγ hγγ hw hρ hw0 hn hbl muMax
  let a := Real.exp 1 * hopBound γ w ρ + 1
  let β := 16 * Real.exp 2 * max bu 0 * Fintype.card s
  let m := a + β + 1
  let c := max KS 1
  have ha1 : 1 ≤ a := by dsimp [a]; nlinarith [hopBound_nonneg γ w ρ, Real.exp_pos 1]
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hm1 : 1 ≤ m := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  let L := KS * a ^ 4 + 4 * (c * m) ^ 3 * (c * β)
  refine ⟨L + 1, by dsimp [L]; positivity, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν t ht
  dsimp only
  set P := update (fun ν ↦ (p ν : ℂ)) ν (p ν + t * Complex.I)
  set G := (cellOperator pN γ w ρ μ b P)⁻¹
  obtain ⟨hT, hS⟩ := hstrip N pN hp p μ b hμ hμ' hb hb' ν t ht
  have hG : ‖G‖ ≤ c := by
    have h4 := hS 4 (by norm_num) le_rfl
    norm_num only [sub_self, Real.rpow_zero, one_mul, Real.rpow_ofNat] at h4
    have hnorm := (toEuclideanLin G).norm_le_schattenNorm (by norm_num : (0 : ℝ) < 4)
    rw [norm_toContinuousLinearMap_toEuclideanLin] at hnorm
    refine hnorm.trans ?_
    by_cases h : (toEuclideanLin G).schattenNorm 4 ≤ 1
    · exact h.trans hc1
    · exact (le_self_pow₀ (le_of_not_ge h) (by norm_num : (4 : ℕ) ≠ 0)).trans
        (h4.trans (le_max_left _ _))
  refine ⟨hT, ?_⟩
  intro k hk j hj hjsum
  have hj4 (i) : j i ≤ 4 :=
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hjsum
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hτ0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN0.le
  have hτ1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  have hz : |((p ν : ℂ) + t * Complex.I).im| ≤ 1 := by
    simpa using ht.trans hg1
  let H := fun l ↦ -((N : ℂ) • cexpCurve (cellHopRate N ν) 0
    (cellHopCoeff pN γ w ρ (fun μ ↦ (p μ : ℂ)) ν) l (p ν + t * Complex.I))
  let B := fun l ↦ (b : ℂ) • cexpCurve (-cellBlockRate (s := s) N ν) (cellBlockRate N ν)
    (cellBlockCoeff N (fun μ ↦ (p μ : ℂ)) ν) l (p ν + t * Complex.I)
  have hsplit (l) : cellOperatorDeriv pN γ w ρ b ν l P = H l + B l := by
    simp only [P, cellOperatorDeriv, cellHopCoeff_update, cellBlockCoeff_update, update_self, H, B]
  have hscale (i) : ‖H (j i)‖ ≤ a * (N : ℝ)⁻¹ ^ (j i - 1) := by
    have hh := l2_opNorm_cellHopCurve_le pN γ w ρ p ν _ hz (j i)
    have hcancel : (N : ℝ) * (N : ℝ)⁻¹ ^ j i = (N : ℝ)⁻¹ ^ (j i - 1) := by
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (hj i).ne'
      rw [hl, Nat.succ_sub_one, pow_succ', ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
    dsimp only [H]
    rw [norm_neg, norm_smul, Complex.norm_natCast]
    calc (N : ℝ) * ‖cexpCurve (cellHopRate N ν) 0
          (cellHopCoeff pN γ w ρ (fun μ ↦ (p μ : ℂ)) ν) (j i) (p ν + t * Complex.I)‖
        ≤ N * ((N : ℝ)⁻¹ ^ j i * Real.exp 1 * hopBound γ w ρ) :=
          mul_le_mul_of_nonneg_left hh hN0.le
      _ = (Real.exp 1 * hopBound γ w ρ) * (N : ℝ)⁻¹ ^ (j i - 1) := by
          rw [← mul_assoc, ← mul_assoc, hcancel]
          ring
      _ ≤ a * (N : ℝ)⁻¹ ^ (j i - 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (by positivity)
  have hH (i) : ‖H (j i)‖ ≤ a := (hscale i).trans
    ((mul_le_mul_of_nonneg_left (pow_le_one₀ hτ0 hτ1) ha0).trans_eq (mul_one _))
  have hB (i) : traceNorm (B (j i)) ≤ β := by
    have hb0 : 0 ≤ b := hbl.le.trans hb
    have hbmax : b ≤ max bu 0 := hb'.trans (le_max_left _ _)
    have hpow : (2 : ℝ) ^ j i ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hj4 i)).trans_eq (by norm_num)
    dsimp only [B]
    rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hb0]
    calc b * traceNorm (cexpCurve (-cellBlockRate (s := s) N ν) (cellBlockRate N ν)
          (cellBlockCoeff N (fun μ ↦ (p μ : ℂ)) ν) (j i) (p ν + t * Complex.I))
        ≤ max bu 0 * (2 ^ j i * Real.exp 2 * Fintype.card s) :=
          mul_le_mul hbmax (traceNorm_cellBlockCurve_le p ν _ hz _) (traceNorm_nonneg _)
            (le_max_right _ _)
      _ ≤ max bu 0 * (16 * Real.exp 2 * Fintype.card s) := by gcongr
      _ = β := by dsimp [β]; ring
  have hHB (i) : ‖H (j i) + B (j i)‖ ≤ m := by
    have hnorm := (toEuclideanLin (B (j i))).norm_le_schattenNorm one_pos
    rw [norm_toContinuousLinearMap_toEuclideanLin] at hnorm
    exact (norm_add_le _ _).trans ((add_le_add (hH i) (hnorm.trans (hB i))).trans
      (by dsimp [m]; linarith))
  have hsum : (∑ i, (j i - 1)) = 4 - (k + 1) := by
    rw [sum_tsub_distrib _ (fun i _ ↦ hj i), hjsum]
    simp
  have hSch : (N : ℝ)⁻¹ ^ (∑ i, (j i - 1)) *
      (toEuclideanLin G).schattenNorm (k + 1) ^ (k + 1) ≤ KS := by
    have h := hS (k + 1 : ℕ) (by positivity) (by exact_mod_cast (show k + 1 ≤ 4 by omega))
    have hexp : (4 : ℝ) - (k + 1 : ℕ) = ((4 - (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hexp, Real.rpow_natCast, Real.rpow_natCast] at h
    simpa only [hsum, Nat.cast_add, Nat.cast_one] using h
  simp_rw [hsplit]
  have hchain := norm_trace_prod_ofFn_mul_add_le_of_scaled G (fun i ↦ H (j i))
    (fun i ↦ B (j i)) (fun i ↦ j i - 1) ha0 hG hm0
    (fun i ↦ (hH i).trans (by dsimp [m]; linarith)) hHB hB hscale hSch
  refine hchain.trans ?_
  have hcm : 1 ≤ c * m := one_le_mul_of_one_le_of_one_le hc1 hm1
  have hfirst : KS * a ^ (k + 1) ≤ KS * a ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by omega)) hKS.le
  have hsecond : (k + 1 : ℝ) * (c * m) ^ k * (c * β) ≤ 4 * (c * m) ^ 3 * (c * β) := by
    gcongr
    · exact_mod_cast (show k + 1 ≤ 4 by omega)
    · omega
  exact (add_le_add hfirst hsecond).trans (by dsimp [L]; linarith)

/-- The third derivative of the logarithmic derivative of the unit-cell determinant is uniformly
bounded on a complex strip. It is the fourth derivative of every valid local logarithm of the
determinant, without requiring a global logarithm branch. -/
theorem exists_norm_iteratedDeriv_logDeriv_det_cellOperator_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (hn : n ≤ 2) {bl bu : ℝ} (hbl : 0 < bl) (muMax : ℝ) :
    ∃ K > 0, ∃ g > 0, g ≤ 1 ∧ ∀ (N : ℕ) [NeZero N]
      (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ (p : Fin (n + 1) → ℝ) (μ b : ℝ),
      0 ≤ μ → μ ≤ muMax → bl ≤ b → b ≤ bu → ∀ (ν : Fin (n + 1)) (t : ℝ), |t| ≤ g →
      let z := (p ν : ℂ) + t * Complex.I
      let A := fun ζ ↦ cellOperator pN γ w ρ μ b (update (fun ν ↦ (p ν : ℂ)) ν ζ)
      IsUnit (A z) ∧
        ‖iteratedDeriv 3 (logDeriv fun ζ ↦ (A ζ).det) z‖ ≤ K := by
  obtain ⟨K, hK, g, hg, hg1, hchain⟩ :=
    exists_norm_trace_cellOperatorDeriv_prod_le (bu := bu) hγ hγγ hw hρ hw0 hn hbl muMax
  refine ⟨26 * K, by positivity, g, hg, hg1, ?_⟩
  intro N _ pN hp p μ b hμ hμ' hb hb' ν t ht
  obtain ⟨hunit, hbound⟩ := hchain N pN hp p μ b hμ hμ' hb hb' ν t ht
  dsimp only
  refine ⟨hunit, ?_⟩
  let P := fun ν ↦ (p ν : ℂ)
  let z := (p ν : ℂ) + t * Complex.I
  let A := fun ζ ↦ cellOperator pN γ w ρ μ b (update P ν ζ)
  let J := fun j ζ ↦ if j = 0 then A ζ else cellOperatorDeriv pN γ w ρ b ν j (update P ν ζ)
  have hjet : ∀ j < 4, ∀ᶠ ζ in 𝓝 z, HasDerivAt (J j) (J (j + 1) ζ) ζ := by
    intro j _
    apply Filter.Eventually.of_forall
    intro ζ
    cases j with
    | zero =>
        simpa only [J, A, Nat.zero_add, Nat.succ_ne_zero, ite_true, ite_false,
          update_idem, update_self] using
          hasDerivAt_cellOperator_update pN γ w ρ μ b (update P ν ζ) ν
    | succ j =>
        simpa only [J, Nat.succ_ne_zero, ite_false, Nat.add_eq_zero_iff, and_false,
          update_idem, update_self] using
          hasDerivAt_cellOperatorDeriv_update pN γ w ρ b (update P ν ζ) ν (j + 1)
  have hfour := iteratedDeriv_three_logDeriv_det hjet hunit
  have htrace := norm_trace_fourth_le ((A z)⁻¹)
    (fun j ↦ cellOperatorDeriv pN γ w ρ b ν j (update P ν z)) hbound
  exact (congrArg norm hfour).trans_le htrace

end AffineSignedPerm
