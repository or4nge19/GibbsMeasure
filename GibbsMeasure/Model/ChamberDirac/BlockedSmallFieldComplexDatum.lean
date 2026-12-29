/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSmallFieldComplex

/-!
# A datum for the first bound at complex links: one link of modulus `1 + δ`

QED3.tex 31a47c5 `prop:small-connection-inverse` (l.7164–7173) at complex links is
`AffineSignedPerm.exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small`. Here its
hypotheses are shown at a displayed datum and the left side of its third clause
`N(F' - F₀) ≤ C_V δ` is shown non-zero.

The averaging-phase clauses are NOT exercised: the blocks are single sites (`L = ℓ₁ = 1`), the
phases are one and the left sides of the two phase clauses are zero. The datum is non-trivial in
the link clause only: one link of modulus `1 + δ ≠ 1`, all other links one. The first two clauses
(invertibility, the inverse bound) hold at the datum; their left sides are not shown non-zero.

* `AffineSignedPerm.exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small_datum`.

## References

* QED3.tex 31a47c5: l.7164–7194.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **A datum for the first bound at complex links: one link of modulus `1 + δ`** (QED3.tex
31a47c5 `prop:small-connection-inverse` l.7164–7173 at complex links,
`exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small`). The averaging-phase clauses are
NOT exercised (single-site blocks, phases one, left sides zero); the first two clauses hold and
their left sides are not shown non-zero. With the constants `ϑ`, `C`, `C_V` of that statement at
`L = 1`, `b = κ = 1`: for every `N` and `δ = 1/(4(C_V C + 1))`, at the datum `p` the reduction of
`ℤ^{n+1}`, `ℓ₁ = 1`, blocks `β = β₁ = id`, `φ₁ = 1`, `Γ = 1`, `c = 1`, `m = 0`, `ψ₁' = ψ_L = 1`
and the link field `z` equal to one except `z(0, e_0) = 1 + δ`, every hypothesis holds (displayed
first), `|z(0, e_0)| ≠ 1`, the operator `F'` is invertible with `N(F'⁻¹) ≤ 2 C`, and
`0 < N(F' - F₀) ≤ C_V δ`, `F₀` the operator at the zero field. The non-zero entry is the hopping
entry of the last bond at the identity chamber: `-δ` times a diagonal entry of
`w_last/2 (ρ - γ_d)`, non-zero since its trace is `w_last ρ |s| / 2` (the `γ_μ` are traceless
for `n ≥ 1`). -/
theorem exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small_datum (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    [Nonempty s] :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), δ = 1 / (4 * (CV * C + 1)) →
      ∀ z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
      z = update (fun _ ↦ 1) (linkEquiv (0, 0)) (1 + δ) →
      (0 < δ ∧
        (∀ x : Fin (n + 1) → ZMod N, Injective (photonCubeSite (ZMod.torusCast N) x 1) ∧
          ({x' | x' = x} : Finset _) = photonCube (ZMod.torusCast N) x 1) ∧
        blockMean (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1 *
          blockMean (fun v ↦ v.1) 1 = blockMean (fun v ↦ v.1) 1 ∧
        (1 : Matrix s s ℂ).IsHermitian ∧ (1 : Matrix s s ℂ) * 1 = 1 ∧
        ‖(1 : ℂ)‖ ^ 2 ≤ 1 * (1 : ℂ).re ∧ 0 ≤ (1 : ℂ).re ∧ 1 ≤ (1 : ℂ).re ∧
        (∀ e, ‖z e - 1‖ ≤ δ ∧ ‖(z e)⁻¹ - 1‖ ≤ δ) ∧
        ‖((1 : ℂˣ) : ℂ)⁻¹ * (1 : ℂˣ) - ((1 : Circle) : ℂ)⁻¹ * (1 : Circle)‖ ≤ 2 * δ ∧
        ‖((1 : ℂˣ) : ℂ)⁻¹ * (1 : ℂˣ) - 1‖ ≤ 2 * δ ∧ CV * δ * C ≤ 1 / 2) ∧
      ‖z (linkEquiv (0, 0))‖ ≠ 1 ∧
      IsUnit (blockedChamberDiracC γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) z
          (1 ⊗ₖ (1 : Matrix s s ℂ))
          (blockMeanUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
          (blockMeanUnits (fun v ↦ v.1) 1) fun _ ↦ 1) ∧
        (weightedRowNorm (expWeight ϑ
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) z
            (1 ⊗ₖ (1 : Matrix s s ℂ))
            (blockMeanUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
            (blockMeanUnits (fun v ↦ v.1) 1) fun _ ↦ 1)⁻¹ : ℝ) ≤ 2 * C ∧
        (weightedRowNorm (expWeight ϑ
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) z
            (1 ⊗ₖ (1 : Matrix s s ℂ))
            (blockMeanUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
            (blockMeanUnits (fun v ↦ v.1) 1) (fun _ ↦ 1) -
          blockedChamberDirac γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ (1 : Matrix s s ℂ))
            (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
            (blockMean (fun v ↦ v.1) 1) fun _ ↦ 1) : ℝ) ≤ CV * δ ∧
        0 < (weightedRowNorm (expWeight ϑ
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) z
            (1 ⊗ₖ (1 : Matrix s s ℂ))
            (blockMeanUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
            (blockMeanUnits (fun v ↦ v.1) 1) (fun _ ↦ 1) -
          blockedChamberDirac γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ (1 : Matrix s s ℂ))
            (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
            (blockMean (fun v ↦ v.1) 1) fun _ ↦ 1) : ℝ) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, H⟩ :=
    exists_weightedRowNorm_blockedChamberDiracC_inv_le_of_small γ w ρ hn hγ hγγ hw hρ hw0 1
      (zero_le_one : (0 : ℝ) ≤ 1) (one_pos : (0 : ℝ) < 1) (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, ?_⟩
  intro N _ δ hδ z hz
  have hK : 0 < CV * C + 1 := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have h4 : δ * (4 * (CV * C + 1)) = 1 := by
    rw [hδ]
    field_simp
  have hδs : CV * δ * C ≤ 1 / 2 := by nlinarith [mul_nonneg hCV hC]
  have hp0 : ∀ a : Fin (n + 1) → Fin 1, ZMod.torusCast N (fun i ↦ ((a i : ℕ) : ℤ)) = 0 :=
    fun a ↦ by
      funext i
      simp
  have hgeo : ∀ x : Fin (n + 1) → ZMod N, Injective (photonCubeSite (ZMod.torusCast N) x 1) ∧
      ({x' | x' = x} : Finset _) = photonCube (ZMod.torusCast N) x 1 := fun x ↦ by
    refine ⟨fun a a' _ ↦ Subsingleton.elim a a', ?_⟩
    ext y
    simp only [photonCube, photonCubeSite, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro rfl
      refine ⟨0, ?_⟩
      rw [hp0, add_zero]
    · rintro ⟨a, rfl⟩
      rw [hp0, add_zero]
  have hzb : ∀ e, ‖z e - 1‖ ≤ δ ∧ ‖(z e)⁻¹ - 1‖ ≤ δ := fun e ↦ by
    rw [hz]
    by_cases he : e = linkEquiv (0, 0)
    · rw [he, update_self]
      have hpos : 0 < 1 + δ := by linarith
      have e2 : ((1 + δ : ℝ) : ℂ) - 1 = ((δ : ℝ) : ℂ) := by push_cast; ring
      have e3 : (((1 + δ : ℝ) : ℂ))⁻¹ - 1 = (((1 + δ)⁻¹ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e2, e3, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hδ0, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith)))]
      have hinv : 1 - δ ≤ (1 + δ)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hpos]
        nlinarith
      exact ⟨le_rfl, by linarith⟩
    · rw [update_of_ne he]
      simp [hδ0.le]
  refine ⟨⟨hδ0, hgeo, blockMean_one_mul_self _, isHermitian_one, mul_one 1, by simp, by simp,
    by simp, hzb, by simp [hδ0.le], by simp [hδ0.le], hδs⟩, ?_, ?_⟩
  · rw [hz, update_self]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact ne_of_gt (by linarith)
  have hH := H N (ZMod.torusCast N)
    (fun μ ↦ ZMod.torusCast_single N μ) 1 (fun x ↦ x) (fun x ↦ ⟨x, hgeo x⟩) (fun x ↦ x)
    (fun x ↦ ⟨x, hgeo x⟩) (fun _ _ h ↦ h) 1 (blockMean_one_mul_self _) 1 isHermitian_one
    (mul_one 1) (fun _ ↦ 1) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) 0 le_rfl
    (by simp) z 1 1 δ hδ0.le hzb (fun _ _ _ ↦ by simp [hδ0.le]) (fun _ _ _ ↦ by simp [hδ0.le])
    (by simpa using hδs)
  simp only [Nat.cast_one, div_one, mul_one] at hH
  obtain ⟨hU, hinv, hdiff⟩ := hH
  refine ⟨hU, hinv, hdiff, ?_⟩
  -- the non-zero entry
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have htr : ∀ μ, (γ μ).trace = 0 := fun μ ↦ by
    obtain ⟨ν, hν⟩ := exists_ne μ
    have hanti : γ ν * γ μ = -(γ μ * γ ν) := by
      have h := hγγ μ ν
      rw [ite_eq_right hν.symm] at h
      exact eq_neg_of_add_eq_zero_right h
    have hsq : γ ν * γ ν + γ ν * γ ν = 2 := by
      have h := hγγ ν ν
      rwa [ite_eq_left rfl] at h
    have hT : (γ μ * (γ ν * γ ν)).trace = 0 := by
      have h1 : (γ μ * (γ ν * γ ν)).trace = (γ ν * γ μ * γ ν).trace := by
        rw [← mul_assoc, Matrix.trace_mul_comm (γ μ * γ ν) (γ ν), ← mul_assoc]
      rw [hanti, neg_mul, Matrix.trace_neg, mul_assoc] at h1
      have h2 : (2 : ℂ) * (γ μ * (γ ν * γ ν)).trace = 0 := by linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    have h2 : (γ μ * (γ ν * γ ν + γ ν * γ ν)).trace = 0 := by
      rw [mul_add, Matrix.trace_add, hT, add_zero]
    rw [hsq, mul_two, Matrix.trace_add] at h2
    linear_combination h2 / 2
  have hhop : (bondHopping γ w ρ 1 (Fin.last (n + 1))).trace ≠ 0 := by
    rw [bondHopping]
    simp [Matrix.trace_sub, Matrix.trace_sum, htr, hρ.ne', (hw0 (Fin.last (n + 1))).ne',
      Fintype.card_ne_zero]
  rw [Matrix.trace] at hhop
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hhop
  have hF : blockedChamberDiracC γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) z
        (1 ⊗ₖ (1 : Matrix s s ℂ))
        (blockMeanUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
        (blockMeanUnits (fun v ↦ v.1) 1) (fun _ ↦ 1) -
      blockedChamberDirac γ w ρ (ZMod.torusCast N) (0 + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
        (1 ⊗ₖ (1 : Matrix s s ℂ))
        (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ v.1) 1)
        (blockMean (fun v ↦ v.1) 1) (fun _ ↦ 1) =
      chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) z -
        chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) fun _ ↦ 1 := by
    rw [blockedChamberDiracC, blockedChamberDirac, blockMean_one, ← chamberDiracC_coe]
    simp only [Circle.coe_one]
    abel
  let a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s := ((0, 1), α)
  let b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s :=
    (chamberNeighbor (ZMod.torusCast N) (0, 1) (Fin.last (n + 1)), α)
  have hphase : bondPhaseC (ZMod.torusCast N) z ((0, 1) : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) (Fin.last (n + 1)) = ((1 + δ : ℝ) : ℂ) := by
    simp [bondPhaseC, hz]
  have hent : (chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) z -
      chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) fun _ ↦ 1) a b ≠ 0 := by
    rw [Matrix.sub_apply, chamberDiracC_apply, chamberDiracC_apply, sub_sub_sub_cancel_left,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last (n + 1))]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [a, b]
      rw [hphase]
      have hone : bondPhaseC (ZMod.torusCast N) (fun _ ↦ (1 : ℂ))
          ((0, 1) : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) (Fin.last (n + 1)) = 1 := by
        simp [bondPhaseC]
      rw [hone]
      have e : (1 : ℂ) * bondHopping γ w ρ 1 (Fin.last (n + 1)) α α -
          ((1 + δ : ℝ) : ℂ) * bondHopping γ w ρ 1 (Fin.last (n + 1)) α α =
          -((δ : ℂ) * bondHopping γ w ρ 1 (Fin.last (n + 1)) α α) := by push_cast; ring
      rw [e, neg_ne_zero]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hδ0.ne') hα
    · intro i _ hi
      simp [bondPhaseC, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hF]
  have h1 := sum_le_weightedRowNorm (w := expWeight ϑ
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
    (A := chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) z -
      chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) fun _ ↦ 1) a
  have h2 := Finset.single_le_sum (f := fun j ↦ expWeight ϑ
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) a j *
      ‖(chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) z -
        chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) fun _ ↦ 1) a j‖₊)
    (fun _ _ ↦ zero_le) (Finset.mem_univ b)
  have h3 : 0 < expWeight ϑ
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) a b *
      ‖(chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) z -
        chamberDiracC (ZMod.torusCast N) γ w ρ (0 + ρ / 2 * ∑ i, w i) fun _ ↦ 1) a b‖₊ :=
    mul_pos (lt_of_lt_of_le one_pos (one_le_expWeight hϑ.le (by simp only [torusDist]; positivity)))
      (nnnorm_pos.2 hent)
  exact_mod_cast h3.trans_le (h2.trans h1)

end AffineSignedPerm
