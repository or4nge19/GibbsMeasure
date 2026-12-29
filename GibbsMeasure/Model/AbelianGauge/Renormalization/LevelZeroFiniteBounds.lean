/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithm
public import GibbsMeasure.Model.ChamberDirac.LevelZeroWeakenedBound

/-!
# The level-zero vertex bounds

QED3.tex 31a47c5 at `k = 0`, prop:rg-step-first-vertex (l.11018–11053, proof l.11114–11144) at
the level-zero first family `G₁(σ, □) = 𝒱_0(Z(σ'), □)` (`levelZeroFirstFamily`, l.11559–11561):
the coefficient bound eq:rg-step-first-vertex-bound with the printed constant `12(1 + ρ) M³`
and the small vertex bound eq:rg-step-first-vertex-small-bound, the inputs of the first
localization at `k = 0` in prop:rgnl-finite-bounds (l.11861, l.11365–11368), and the first
activity bound eq:rgnl-E3-bound at `k = 0`.

## Main results

* `sum_norm_chamberGamma_apply`, `sum_norm_bondHopping_chamberGamma_last_le`: the entry sum of
  the last hopping block `M₃ = (w₃/2)(ρ ∓ γ_μ)` is at most `2 |w₃| (|ρ| + 1)`, i.e.
  `12(1 + ρ)` at `w₃ = 6` (l.11129–11134: `γ_μ` has four entries of modulus one).
* `exists_bondPhaseC_expLinkC_last`, `norm_bondPhaseC_expLinkC_last_sub_one_le`,
  `norm_cexp_sub_one_le_of_small`: the last-bond phases of `e^{iqZ}` are `e^{±iqZ(b)}` on a bond
  `b` meeting the site, and `|e^{±iqZ(b)} - 1| ≤ 2 q |Z(b)|` for `q |Z(b)| ≤ 1` (l.11139–11140).
* `weightedCoeffNorm_levelZeroFirstFamily_zero_le` (any hopping bound `K_h`),
  `weightedCoeffNorm_levelZeroFirstFamily_zero_chamberGamma_le` (eq:rg-step-first-vertex-bound at
  `k = 0`, printed constant `12(1 + ρ) M³`).
* `weightedCoeffNorm_levelZeroFirstFamily_zero_small_le` (eq:rg-step-first-vertex-small-bound at
  `k = 0`: `‖𝒱_0(Z, □)‖_{h_0/2} ≤ 6(1 + ρ) M³ q^{1/2-ε/2} ≤ 12 M³ q^{1/2-ε/2}`),
  `weightedCoeffNorm_levelZeroFirstFamily_zero_le_rpow` (under `96 M³ q^{1/4} ≤ 1` of
  eq:rgnl-fixed-smallness, the bound `q^{1/4-5ε}`, l.11149–11152, l.11365–11368); witness of the
  smallness premise `exists_ne_zero_levelZeroVertex_small`.
* `levelZeroFirstFamily_mem_even`, `sum_levelZeroFirstFamily`,
  `weightedCoeffNorm_levelZeroFirstActivity_le_four`, `weightedCoeffNorm_levelZeroFirstActivity_le`:
  eq:rgnl-E3-bound at `k = 0` (l.11818–11821, l.11861): `E_{≤3} = Loc G₁` (no substitution) has
  `‖E_{≤3}(Y)‖_{h_0/2} ≤ 4 c_X K₀ e^{1/4-5ε} e^{-a₁ d_M(Y)}`, hence the printed `8 c_X K_pol`.
* `weightedCoeffNorm_levelZeroLocalInteraction_le`,
  `weightedCoeffNorm_levelZeroLocalInteraction_le_secondInput`: the level-zero mass form
  `‖-m' ⟨ψ̄, ψ⟩_□‖_{h_0} ≤ 32 M³ e^{1/4-8ε}` for `|m'| ≤ 8 e^{3/4-8ε}` (l.11835–11846), and the
  input `hyI` of the second localization at `k = 0`; witness `exists_ne_zero_norm_le_levelZeroMass`.
* `sum_norm_levelZeroDiagonal_apply_le`, `sum_norm_levelZeroDiagonal_mul_apply_le`,
  `levelZero_holderPair_long`, `AffineSignedPerm.sum_norm_evalMatrix_apply_le`: the rows of
  `H_0(s'')` (at most `R⁸`), every pair long at level zero, the columns of an evaluation matrix.
* `sum_norm_barLevelZeroFluctuationField_le` (the premise `hWb`), and
  `sum_norm_levelZeroFluctuationField_le_of_rows`, `exists_sum_norm_levelZeroFluctuationField_le`
  (the premise `hW`): eq:rgnl-W-bound at `k = 0` (l.11795–11796, proof l.11804–11814),
  `w_W ∑ |W̄_0^#| ≤ 28 R⁸` and `w_W ∑ |W_0^#| ≤ 28 R⁸ · 2⁵ R²⁷ G₀` on the polydisc `‖s''_□‖ ≤ R`,
  the row bound of `Γ_0` being `AffineSignedPerm.exists_sum_norm_levelZeroCovariance_apply_le`.
* `exists_sum_norm_levelZeroFluctuationField_le_splitGaugeDomain`: `hW` and `hWb` at every point
  of `R̃_0^- × 𝔛_0` (the reference `exists_levelZeroReference_of_mem_splitGaugeDomain`);
  `exists_levelZeroFluctuationField_hypotheses`: the hypotheses of eq:rgnl-W-bound at `k = 0` hold
  together with a nonzero connection.
* `levelZero_secondShift_weights_le`: the weights of the second localization at `k = 0`
  (l.11889–11896, from `112 C_w² c_γ e^{2ε} ≤ 3` and `88 M³ e^{1/4-6ε} ≤ 1`).
* `weightedCoeffNorm_levelZeroFiniteActivity_le_of_fluctuationField`,
  `exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain`: eq:rgnl-F-bound at
  `k = 0` (l.11822–11824) with the printed `H_cl = 36 c_X² K₀² e^{1/4-5ε}`, on `R̃_0^- × 𝔛_0`
  a reduction to the photon box bound; the holomorphy and norm reductions of `E_0^#`, `E_0^*`
  without the premise `hFb`:
  `exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain_of_photon`,
  `exists_activityNorm_levelZeroScaledCorrection_le_of_photon`.
* `exists_photonConstants_levelZeroFiniteBounds`: the `F`-bound, the holomorphy of `E_0^#` and the
  norm of `E_0^*` at `k = 0` with ONE set of constants, the photon box bound discharged at the
  photon constants `(C_P, γ_P)` (prop:photon-domain-preservation at `n = L^0`) and `r₁ > 1`
  derived (`one_lt_contourRadius₁_of_small`).
* `exists_chargeCeiling_levelZeroFiniteBounds_conditions`: the hypotheses of the three clauses
  hold together below ONE charge ceiling, the constants in the order of prop:ordered-constants
  (`κ`, `L`, the fermion and photon constants, `γ_w`, `c_γ`, `M`, `C_w`, `ε`, `ē`), at the printed
  weight `C_w = topConst …` and the printed box radius `(-log e)^p`
  (`eventually_neg_log_rpow_le`).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.11018–11152,
  l.11246–11259, l.11365–11368, l.11795–11814, l.11861; MBM1 l.6228–6289; prop:ordered-constants
  l.20854–20918.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section Spin

/-- **The entries of a chamber Dirac matrix** (QED3.tex 31a47c5 l.11132–11134: "`γ_μ` has four
entries of modulus one"): `∑_{α β} |(γ_μ)_{α β}| = 4` for `γ_μ = diag(σ_μ, -σ_μ)`. Home: next to
`chamberGamma` (`ChamberActivitySpace`). -/
theorem sum_norm_chamberGamma_apply (μ : Fin 3) :
    ∑ α, ∑ β, ‖chamberGamma μ α β‖ = 4 := by
  fin_cases μ <;>
    simp [chamberGamma, pauli, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num

/-- The entries of the identity matrix sum to the dimension. -/
theorem sum_sum_norm_one_apply {s : Type*} [Fintype s] [DecidableEq s] :
    ∑ α : s, ∑ β : s, ‖(1 : Matrix s s ℂ) α β‖ = Fintype.card s := by
  have h : ∀ α : s, ∑ β, ‖(1 : Matrix s s ℂ) α β‖ = 1 := fun α ↦ by
    rw [Finset.sum_eq_single α (fun β _ hβ ↦ by rw [one_apply_ne (Ne.symm hβ), norm_zero])
      (fun h ↦ absurd (mem_univ α) h), one_apply_eq, norm_one]
  rw [Finset.sum_congr rfl fun α _ ↦ h α, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- **The entry sum of the last hopping block** ([NL1, prop:rg-step-first-vertex], proof, QED3.tex
31a47c5 l.11129–11134): for the chamber Dirac matrices, any weights and any `ρ`,
`∑_{α β} |w(x, x^{(3)})_{α β}| ≤ 2 |w₃| (|ρ| + 1)`, since `w(x, x^{(3)}) = (w₃/2)(ρ ∓ γ_μ)`
(`bondDirection_last`); at the standard `w₃ = 6` and `ρ ≥ 0` this is the printed `12(1 + ρ)`. -/
theorem sum_norm_bondHopping_chamberGamma_last_le (w : Fin 4 → ℝ) (ρ : ℝ)
    (r : SignedPerm (Fin 3)) :
    ∑ α, ∑ β, ‖bondHopping chamberGamma w ρ r (Fin.last 3) α β‖ ≤
      2 * |w (Fin.last 3)| * (|ρ| + 1) := by
  set ν := r.right 0
  set t : ℂ := (((r.left ν : ℤ) : ℝ) : ℂ) with ht
  have hd : ∑ μ, (bondDirection r (Fin.last 3) μ : ℂ) • chamberGamma μ = t • chamberGamma ν := by
    rw [bondDirection_last (n := 2), Finset.sum_eq_single ν (fun μ _ hμ ↦ by
      rw [Pi.single_eq_of_ne hμ, Complex.ofReal_zero, zero_smul])
      (fun h ↦ absurd (mem_univ ν) h), Pi.single_eq_same]
  have htn : ‖t‖ = 1 := by
    rcases Int.units_eq_one_or (r.left ν) with h | h <;> simp [ht, h]
  have hentry : ∀ α β, ‖bondHopping chamberGamma w ρ r (Fin.last 3) α β‖ ≤
      |w (Fin.last 3)| / 2 * (|ρ| * ‖(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) α β‖ +
        ‖chamberGamma ν α β‖) := fun α β ↦ by
    rw [bondHopping, hd, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_mul, htn, one_mul]
  calc _ ≤ ∑ α, ∑ β, |w (Fin.last 3)| / 2 *
        (|ρ| * ‖(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) α β‖ + ‖chamberGamma ν α β‖) :=
        sum_le_sum fun α _ ↦ sum_le_sum fun β _ ↦ hentry α β
    _ = |w (Fin.last 3)| / 2 *
        (|ρ| * ∑ α, ∑ β, ‖(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) α β‖ +
          ∑ α, ∑ β, ‖chamberGamma ν α β‖) := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * |w (Fin.last 3)| * (|ρ| + 1) := by
        rw [sum_sum_norm_one_apply, sum_norm_chamberGamma_apply, Fintype.card_sum,
          Fintype.card_fin]
        push_cast
        ring

end Spin

section Phase

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The last-bond phases of `e^{iqZ}`** (QED3.tex 31a47c5 l.11114–11116): at a chamber site
`x`, the complex bond phase of the last bond of the link field `e^{iqA}` is `e^{iqA(b)}` or
`e^{-iqA(b)}` for a link `b = (c, ν)` with an endpoint at the photon site of `x`. -/
theorem exists_bondPhaseC_expLinkC_last (q : ℝ) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) :
    ∃ c ν, (c = x.1 ∨ c + p (Pi.single ν 1) = x.1) ∧
      (bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)) =
          Complex.exp (Complex.I * q * A (linkEquiv (c, ν))) ∨
        bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)) =
          Complex.exp (-(Complex.I * q * A (linkEquiv (c, ν))))) := by
  rw [bondPhaseC, ite_eq_left rfl]
  split_ifs
  · exact ⟨x.1, x.2.right 0, Or.inl rfl, Or.inl rfl⟩
  · refine ⟨x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0, Or.inr (sub_add_cancel _ _),
      Or.inr ?_⟩
    rw [Complex.exp_neg]
    rfl

/-- **The last-bond phases of `e^{iqZ}` near one** (both orientations): if
`|e^{±iqA(b)} - 1| ≤ δ` on the links `b` with an endpoint at the photon site of `x`, then the last
bond phase at `x` and its inverse (the phase at `x^{(3)}`, `bondPhaseC_chamberNeighbor`) are within
`δ` of one. -/
theorem norm_bondPhaseC_expLinkC_last_sub_one_le (q : ℝ) (A : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) {δ : ℝ}
    (hA : ∀ c ν, (c = x.1 ∨ c + p (Pi.single ν 1) = x.1) →
      ‖Complex.exp (Complex.I * q * A (linkEquiv (c, ν))) - 1‖ ≤ δ ∧
        ‖Complex.exp (-(Complex.I * q * A (linkEquiv (c, ν)))) - 1‖ ≤ δ) :
    ‖bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)) - 1‖ ≤ δ ∧
      ‖(bondPhaseC p (expLinkC q A) x (Fin.last (n + 1)))⁻¹ - 1‖ ≤ δ := by
  obtain ⟨c, ν, hc, h⟩ := exists_bondPhaseC_expLinkC_last p q A x
  have h12 := hA c ν hc
  rcases h with h | h <;> rw [h]
  · exact ⟨h12.1, by rw [← Complex.exp_neg]; exact h12.2⟩
  · exact ⟨h12.2, by rw [← Complex.exp_neg, neg_neg]; exact h12.1⟩

end Phase

/-- **The phase of a small bond field** (QED3.tex 31a47c5 l.11139–11140, "`|e^{iqZ(b)} - 1| ≤
2q|Z(b)|`", with `Z(b)` complex): if `q ≥ 0` and `q |Z| ≤ δ ≤ 1`, then `|e^{±iqZ} - 1| ≤ 2δ`. -/
theorem norm_cexp_sub_one_le_of_small {q δ : ℝ} (hq : 0 ≤ q) (hδ : δ ≤ 1) {Z : ℂ}
    (hZ : q * ‖Z‖ ≤ δ) :
    ‖Complex.exp (Complex.I * q * Z) - 1‖ ≤ 2 * δ ∧
      ‖Complex.exp (-(Complex.I * q * Z)) - 1‖ ≤ 2 * δ := by
  have hn : ‖Complex.I * q * Z‖ ≤ δ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    exact hZ
  refine ⟨(Complex.norm_exp_sub_one_le (hn.trans hδ)).trans (by linarith), ?_⟩
  refine (Complex.norm_exp_sub_one_le (by rw [norm_neg]; exact hn.trans hδ)).trans ?_
  rw [norm_neg]
  linarith

/-- **The weight product of the small vertex bound** (QED3.tex 31a47c5 l.11140–11142): for
`0 ≤ q ≤ 1` and `ε ≥ 0`, at `w = h_0/2 = (q^{-1/4}/2, q^{-1/4+ε}/2)`,
`q^{1-ε/2} w₁ (w₁ + w₂) = ¼ q^{1/2-ε/2} (1 + q^ε) ≤ ½ q^{1/2-ε/2}`. -/
theorem rpow_mul_levelZeroVertexWeight_le {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) :
    q ^ (1 - ε / 2) * (q ^ (-1 / 4 : ℝ) / 2 * (q ^ (-1 / 4 : ℝ) / 2 + q ^ (-1 / 4 + ε) / 2)) ≤
      q ^ (1 / 2 - ε / 2) / 2 := by
  rcases hq0.eq_or_lt with rfl | hq
  · rw [Real.zero_rpow (by norm_num : (-1 / 4 : ℝ) ≠ 0), zero_div, zero_mul, mul_zero]
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) (1 / 2 - ε / 2)
    linarith
  have ha : q ^ (-1 / 4 + ε) = q ^ (-1 / 4 : ℝ) * q ^ ε := Real.rpow_add hq _ _
  have hb : q ^ ε ≤ 1 := Real.rpow_le_one hq0 hq1 hε
  have hb0 : 0 ≤ q ^ ε := Real.rpow_nonneg hq0 ε
  have hc : q ^ (1 - ε / 2) * (q ^ (-1 / 4 : ℝ) * q ^ (-1 / 4 : ℝ)) = q ^ (1 / 2 - ε / 2) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 1
    ring
  have hc0 : 0 ≤ q ^ (1 / 2 - ε / 2) := Real.rpow_nonneg hq0 _
  have e : q ^ (1 - ε / 2) * (q ^ (-1 / 4 : ℝ) / 2 * (q ^ (-1 / 4 : ℝ) / 2 +
      q ^ (-1 / 4 + ε) / 2)) = q ^ (1 / 2 - ε / 2) * (1 + q ^ ε) / 4 := by
    rw [ha, ← hc]
    ring
  rw [e]
  nlinarith

section LevelZeroVertex

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  (q : ℝ)

omit [NeZero K] [NeZero K'] in
/-- **The coefficient bound of the level-zero vertex at any hopping bound** (the `k = 0` instance
of `weightedCoeffNorm_firstVertex_le` at the level-zero first family, QED3.tex 31a47c5
l.11039–11044 and its proof l.11114–11137): on the `M`-cubes `(ℤ/K)³` of `(ℤ/N)³`, `M K = N`
(`M = s_c`), if the last hopping blocks have entry sums at most `K_h` and
`|e^{±iqZ(b)} - 1| ≤ δ` on the links meeting the cube `□ = {c₀}`, then for any generator weights
`w₁, w₂ ≥ 0`, `‖G₁(σ, □)‖_{w₁,w₂} ≤ M³ K_h w₁ (w₁ + w₂) δ`: the site measure `1/48` against the
`48 M³` chamber sites of the cube (`polymerVolume_cubeIndex_singleton_le`). -/
theorem weightedCoeffNorm_levelZeroFirstFamily_zero_le [LinearOrder (ActivityLeg N sc s)]
    (hNK : sc * K = N) {Kh : ℝ}
    (hK : ∀ r, ∑ α, ∑ β, ‖bondHopping γ w ρ r (Fin.last 3) α β‖ ≤ Kh) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (c₀ : Fin 3 → ZMod K) (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    {δ : ℝ}
    (hδ : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      LatticeLink.Meets (fun ν ↦ p (Pi.single ν 1)) {c | cubeIndex sc K c = c₀} l →
        ‖Complex.exp (Complex.I * q * Zf (fun i ↦ σ (.inl i)) l) - 1‖ ≤ δ ∧
          ‖Complex.exp (-(Complex.I * q * Zf (fun i ↦ σ (.inl i)) l)) - 1‖ ≤ δ) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))
        (fun j ↦ activityLegWeight w₁ w₂ (ofLex j).1)
        (levelZeroFirstFamily γ w ρ p q Zf 0 {c₀} σ) ≤
      (sc : ℝ) ^ 3 * Kh * (w₁ * (w₁ + w₂)) * δ := by
  have hK0 : 0 ≤ Kh := (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (hK 1)
  have hA : ∀ x : ChamberSite N, cubeIndex sc K x.1 = c₀ → ∀ c ν,
      (c = x.1 ∨ c + p (Pi.single ν 1) = x.1) →
      ‖Complex.exp (Complex.I * q * (fun c ↦ Zf (fun i ↦ σ (.inl i))
          (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (c, ν))) - 1‖ ≤ δ ∧
        ‖Complex.exp (-(Complex.I * q * (fun c ↦ Zf (fun i ↦ σ (.inl i))
          (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (c, ν)))) - 1‖ ≤ δ := by
    intro x hx c ν hc
    simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
    refine hδ ⟨c, ν⟩ ?_
    rcases hc with rfl | hc
    · exact Or.inl hx
    · exact Or.inr (show cubeIndex sc K (c + p (Pi.single ν 1)) = c₀ by rw [hc]; exact hx)
  have hcard := polymerVolume_cubeIndex_singleton_le hNK (ν := 1 / 48) (M := (sc : ℝ))
    (by norm_num) (by ring) c₀
  rw [polymerVolume] at hcard
  simp only [levelZeroFirstFamily, Matrix.cons_val_zero, card_singleton, ↓reduceIte]
  refine (weightedCoeffNorm_firstVertex_le (K := Kh) (δ := δ) p γ w ρ
    (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2)) (fun a ↦ toLex (Sum.inl a, 1))
    (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
    (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
    (fun j ↦ activityLegWeight_nonneg hw₁ hw₂ _) hw₁ hw₂ (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) hK (1 / 48) _ _ (fun x hx ↦ ?_) (fun x hx ↦ ?_)).trans ?_
  · have hx' : cubeIndex sc K x.1 = c₀ := by simpa using hx
    exact (norm_bondPhaseC_expLinkC_last_sub_one_le p q _ x (hA x hx')).1
  · have hx' : cubeIndex sc K x.1 = c₀ := by simpa using hx
    rw [bondPhaseC_chamberNeighbor]
    exact (norm_bondPhaseC_expLinkC_last_sub_one_le p q _ x (hA x hx')).2
  · have hν : ‖(1 / 48 : ℂ)‖ = 1 / 48 := by norm_num
    have hS : ‖(1 / 48 : ℂ)‖ *
        (#({x | cubeIndex sc K x.1 ∈ ({c₀} : Finset _)} : Finset (ChamberSite N)) : ℝ) ≤
          (sc : ℝ) ^ 3 := by
      rw [hν]
      exact hcard
    have hδ0 : 0 ≤ δ := by
      obtain ⟨y, hy⟩ := LargeField.cubeIndex_surjective (ι := Fin 3) (m := N) hNK.symm c₀
      exact (norm_nonneg _).trans (hδ ⟨y, 0⟩ (Or.inl hy)).1
    have hW : 0 ≤ w₁ * (w₁ + w₂) := by positivity
    calc ‖(1 / 48 : ℂ)‖ *
          (#({x | cubeIndex sc K x.1 ∈ ({c₀} : Finset _)} : Finset (ChamberSite N)) : ℝ) * Kh *
            δ * (w₁ * (w₁ + w₂))
        = (‖(1 / 48 : ℂ)‖ *
          (#({x | cubeIndex sc K x.1 ∈ ({c₀} : Finset _)} : Finset (ChamberSite N)) : ℝ)) *
            (Kh * (w₁ * (w₁ + w₂)) * δ) := by ring
      _ ≤ (sc : ℝ) ^ 3 * (Kh * (w₁ * (w₁ + w₂)) * δ) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (sc : ℝ) ^ 3 * Kh * (w₁ * (w₁ + w₂)) * δ := by ring

omit [NeZero K] [NeZero K'] in
/-- **[NL1, eq:rg-step-first-vertex-bound] at `k = 0`** (QED3.tex 31a47c5 l.11039–11044, proof
l.11114–11137, at the level-zero first family): with the chamber Dirac matrices, the last weight
`w₃ = 6` of the standard weights (l.734) and `ρ ≥ 0`, on the `M`-cubes of `(ℤ/N)³`, `M K = N`,
for any generator weights `w₁, w₂ ≥ 0` and `|e^{±iqZ(b)} - 1| ≤ δ` on the oriented bonds meeting
the cube `□ = {c₀}`, `‖𝒱_0(Z, □)‖_{w₁,w₂} ≤ 12(1 + ρ) M³ w₁ (w₁ + w₂) δ`. Only `w₃ = 6` and
`ρ ≥ 0` are used (the source's `0 < ρ < 1`, l.10244). -/
theorem weightedCoeffNorm_levelZeroFirstFamily_zero_chamberGamma_le
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (hNK : sc * K = N)
    (hw : w (Fin.last 3) = 6) (hρ : 0 ≤ ρ) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (c₀ : Fin 3 → ZMod K) (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    {δ : ℝ}
    (hδ : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      LatticeLink.Meets (fun ν ↦ p (Pi.single ν 1)) {c | cubeIndex sc K c = c₀} l →
        ‖Complex.exp (Complex.I * q * Zf (fun i ↦ σ (.inl i)) l) - 1‖ ≤ δ ∧
          ‖Complex.exp (-(Complex.I * q * Zf (fun i ↦ σ (.inl i)) l)) - 1‖ ≤ δ) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun j ↦ activityLegWeight w₁ w₂ (ofLex j).1)
        (levelZeroFirstFamily chamberGamma w ρ p q Zf 0 {c₀} σ) ≤
      12 * (1 + ρ) * (sc : ℝ) ^ 3 * (w₁ * (w₁ + w₂)) * δ := by
  have hK : ∀ r, ∑ α, ∑ β, ‖bondHopping chamberGamma w ρ r (Fin.last 3) α β‖ ≤ 12 * (1 + ρ) :=
    fun r ↦ (sum_norm_bondHopping_chamberGamma_last_le w ρ r).trans_eq (by
      rw [hw, abs_of_nonneg hρ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      ring)
  refine (weightedCoeffNorm_levelZeroFirstFamily_zero_le chamberGamma w ρ p q hNK hK hw₁ hw₂ Zf
    c₀ σ hδ).trans_eq ?_
  ring

omit [NeZero K] [NeZero K'] in
/-- **[NL1, eq:rg-step-first-vertex-small-bound] at `k = 0`** (QED3.tex 31a47c5 l.11045–11053,
proof l.11139–11144): if `0 ≤ q ≤ 1` and `q |Z(b)| ≤ ½ q^{1-ε/2}` on the bonds meeting the cube
`□ = {c₀}` (complex `Z`), then at the weights `h_0/2 = (q^{-1/4}/2, q^{-1/4+ε}/2)`
`‖𝒱_0(Z, □)‖_{h_0/2} ≤ 6(1 + ρ) M³ q^{1/2-ε/2} ≤ 12 M³ q^{1/2-ε/2}` (`w₃ = 6`, `0 ≤ ρ ≤ 1`,
`0 ≤ ε ≤ 2`; the source has `0 < ρ < 1`, `0 < ε ≤ 1/200`). Proof as printed:
`|e^{±iqZ(b)} - 1| ≤ 2q|Z(b)| ≤ q^{1-ε/2}` (`norm_cexp_sub_one_le_of_small`) and
`w₁ (w₁ + w₂) ≤ ½ q^{-1/2}` (`rpow_mul_levelZeroVertexWeight_le`). -/
theorem weightedCoeffNorm_levelZeroFirstFamily_zero_small_le
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (hNK : sc * K = N)
    (hw : w (Fin.last 3) = 6) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (c₀ : Fin 3 → ZMod K) (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      LatticeLink.Meets (fun ν ↦ p (Pi.single ν 1)) {c | cubeIndex sc K c = c₀} l →
        q * ‖Zf (fun i ↦ σ (.inl i)) l‖ ≤ q ^ (1 - ε / 2) / 2) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
        (levelZeroFirstFamily chamberGamma w ρ p q Zf 0 {c₀} σ) ≤
      6 * (1 + ρ) * (sc : ℝ) ^ 3 * q ^ (1 / 2 - ε / 2) ∧
    6 * (1 + ρ) * (sc : ℝ) ^ 3 * q ^ (1 / 2 - ε / 2) ≤ 12 * (sc : ℝ) ^ 3 * q ^ (1 / 2 - ε / 2) := by
  have hr1 : q ^ (1 - ε / 2) ≤ 1 := Real.rpow_le_one hq0 hq1 (by linarith)
  have hc0 : 0 ≤ q ^ (1 / 2 - ε / 2) := Real.rpow_nonneg hq0 _
  refine ⟨(weightedCoeffNorm_levelZeroFirstFamily_zero_chamberGamma_le w ρ p q hNK hw hρ0
    (div_nonneg (Real.rpow_nonneg hq0 _) (by norm_num))
    (div_nonneg (Real.rpow_nonneg hq0 _) (by norm_num)) Zf c₀ σ (δ := q ^ (1 - ε / 2))
    (fun l hl ↦ ?_)).trans ?_, ?_⟩
  · have h := norm_cexp_sub_one_le_of_small hq0 (by linarith) (hZ l hl)
    rwa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at h
  · have hv := rpow_mul_levelZeroVertexWeight_le hq0 hq1 hε0
    calc 12 * (1 + ρ) * (sc : ℝ) ^ 3 * (q ^ (-1 / 4 : ℝ) / 2 * (q ^ (-1 / 4 : ℝ) / 2 +
          q ^ (-1 / 4 + ε) / 2)) * q ^ (1 - ε / 2)
        = 12 * (1 + ρ) * (sc : ℝ) ^ 3 * (q ^ (1 - ε / 2) * (q ^ (-1 / 4 : ℝ) / 2 *
          (q ^ (-1 / 4 : ℝ) / 2 + q ^ (-1 / 4 + ε) / 2))) := by ring
      _ ≤ 12 * (1 + ρ) * (sc : ℝ) ^ 3 * (q ^ (1 / 2 - ε / 2) / 2) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 6 * (1 + ρ) * (sc : ℝ) ^ 3 * q ^ (1 / 2 - ε / 2) := by ring
  · have h6 : 6 * (1 + ρ) ≤ 12 := by linarith
    gcongr

/-- **The charge condition of the level-zero vertex** (eq:rgnl-fixed-smallness, QED3.tex 31a47c5
l.11256, `96 M³ e^{1/4} ≤ 1`; used at l.11149–11152 and l.11365–11368): for `0 < q ≤ 1`, `ε ≥ 0`,
`96 M³ q^{1/4} ≤ 1` gives `12 M³ q^{1/2-ε/2} ≤ q^{1/4-5ε}` (with room `1/8`). -/
theorem twelve_mul_rpow_le_rpow_of_charge {q ε M : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (h96 : 96 * M ^ 3 * q ^ (1 / 4 : ℝ) ≤ 1) :
    12 * M ^ 3 * q ^ (1 / 2 - ε / 2) ≤ q ^ (1 / 4 - 5 * ε) := by
  have e : q ^ (1 / 2 - ε / 2) = q ^ (1 / 4 - 5 * ε) * (q ^ (1 / 4 : ℝ) * q ^ (9 * ε / 2)) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]
    congr 1
    ring
  have h9 : q ^ (9 * ε / 2) ≤ 1 := Real.rpow_le_one hq.le hq1 (by positivity)
  have h90 : 0 ≤ q ^ (9 * ε / 2) := Real.rpow_nonneg hq.le _
  have ha : 0 ≤ q ^ (1 / 4 - 5 * ε) := Real.rpow_nonneg hq.le _
  have hb : 0 ≤ q ^ (1 / 4 : ℝ) := Real.rpow_nonneg hq.le _
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  have hx : 12 * M ^ 3 * (q ^ (1 / 4 : ℝ) * q ^ (9 * ε / 2)) ≤ 1 := by
    have h1 : M ^ 3 * q ^ (1 / 4 : ℝ) * q ^ (9 * ε / 2) ≤ M ^ 3 * q ^ (1 / 4 : ℝ) :=
      mul_le_of_le_one_right (mul_nonneg hM3 hb) h9
    nlinarith
  rw [e]
  calc 12 * M ^ 3 * (q ^ (1 / 4 - 5 * ε) * (q ^ (1 / 4 : ℝ) * q ^ (9 * ε / 2)))
      = q ^ (1 / 4 - 5 * ε) * (12 * M ^ 3 * (q ^ (1 / 4 : ℝ) * q ^ (9 * ε / 2))) := by ring
    _ ≤ q ^ (1 / 4 - 5 * ε) * 1 := mul_le_mul_of_nonneg_left hx ha
    _ = q ^ (1 / 4 - 5 * ε) := mul_one _

omit [NeZero K] [NeZero K'] in
/-- **The level-zero vertex in the `h_0/2` norm** (QED3.tex 31a47c5 l.11149–11152 and
l.11365–11368, "`96 M³ e^{1/4} ≤ 1` gives its bound `e^{1/4-5ε}` in the `h/2` norm"): under the
hypotheses of `weightedCoeffNorm_levelZeroFirstFamily_zero_small_le` with `0 < q` and the charge
condition `96 M³ q^{1/4} ≤ 1` of eq:rgnl-fixed-smallness, `‖𝒱_0(Z, □)‖_{h_0/2} ≤ q^{1/4-5ε}`. -/
theorem weightedCoeffNorm_levelZeroFirstFamily_zero_le_rpow
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (hNK : sc * K = N)
    (hw : w (Fin.last 3) = 6) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) (h96 : 96 * (sc : ℝ) ^ 3 * q ^ (1 / 4 : ℝ) ≤ 1)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (c₀ : Fin 3 → ZMod K) (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod N) (Fin 3),
      LatticeLink.Meets (fun ν ↦ p (Pi.single ν 1)) {c | cubeIndex sc K c = c₀} l →
        q * ‖Zf (fun i ↦ σ (.inl i)) l‖ ≤ q ^ (1 - ε / 2) / 2) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
        (levelZeroFirstFamily chamberGamma w ρ p q Zf 0 {c₀} σ) ≤ q ^ (1 / 4 - 5 * ε) := by
  have h := weightedCoeffNorm_levelZeroFirstFamily_zero_small_le w ρ p q hNK hw hρ0 hρ1 hq.le hq1
    hε0 hε2 Zf c₀ σ hZ
  exact (h.1.trans h.2).trans
    (twelve_mul_rpow_le_rpow_of_charge hq hq1 hε0 (Nat.cast_nonneg sc) h96)

/-- **The bond smallness at `k = 0` from the photon bound**: for `q > 0`,
`q · ½ q^{-ε/2} = ½ q^{1-ε/2}` (prop:rgnl-contour-domains' `|Z|_* ≤ ½ e^{-ε/2}`, l.11295, is the
smallness premise `q |Z(b)| ≤ ½ q^{1-ε/2}` of eq:rg-step-first-vertex-small-bound at `e = q`). -/
theorem mul_rpow_neg_div_two_div_two {q : ℝ} (hq : 0 < q) (ε : ℝ) :
    q * (q ^ (-ε / 2) / 2) = q ^ (1 - ε / 2) / 2 := by
  rw [show (1 - ε / 2 : ℝ) = 1 + -ε / 2 by ring, Real.rpow_add hq, Real.rpow_one]
  ring

omit [NeZero N] [NeZero K] [NeZero K'] in
/-- **The smallness premise of the level-zero vertex is satisfiable by a nonzero field** (witness
of `hZ` of `weightedCoeffNorm_levelZeroFirstFamily_zero_small_le`, and of the photon premises of
the level-zero first activity bound): for `q > 0` the constant real field `Z = ½ q^{-ε/2}` (the
source's bound `|Z|_* ≤ ½ e^{-ε/2}` of prop:rgnl-contour-domains, l.11295, attained) is entire in
the parameters, has `|Z(b)| ≤ ½ q^{-ε/2}` and `q |Z(b)| ≤ ½ q^{1-ε/2}` on every bond. -/
theorem exists_ne_zero_levelZeroVertex_small {q ε : ℝ} (hq : 0 < q) :
    ∃ Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ,
      Zf ≠ 0 ∧ (∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l) ∧
        ∀ σ' l, ‖Zf σ' l‖ ≤ q ^ (-ε / 2) / 2 ∧ q * ‖Zf σ' l‖ ≤ q ^ (1 - ε / 2) / 2 := by
  have hpos : 0 < q ^ (-ε / 2) / 2 := by have := Real.rpow_pos_of_pos hq (-ε / 2); positivity
  have hn : ‖((q ^ (-ε / 2) / 2 : ℝ) : ℂ)‖ = q ^ (-ε / 2) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine ⟨fun _ _ ↦ ((q ^ (-ε / 2) / 2 : ℝ) : ℂ), fun h ↦ ?_, fun _ ↦ differentiable_const _,
    fun _ _ ↦ ⟨hn.le, ?_⟩⟩
  · have h0 := congrFun (congrFun h 0) ⟨0, 0⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact hpos.ne' h0
  · rw [hn, mul_rpow_neg_div_two_div_two hq]

end LevelZeroVertex

section LevelZeroFirstActivity

open SimpleGraph EuclideanSpace

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ)

omit [NeZero K] [NeZero K'] in
/-- **The level-zero first families are even** (every term of `𝒱_0` is a product of two
generators, `firstVertex_mem_even`; `G₂ = G₃ = 0`). -/
theorem levelZeroFirstFamily_mem_even {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    levelZeroFirstFamily γ w ρ p q Zf i X σ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) := by
  fin_cases i
  · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs
    · exact firstVertex_mem_even _ _ _ _ _ _ _ _ _ _ _
    · exact Subalgebra.zero_mem _
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

omit [NeZero K] [NeZero K'] in
/-- **The sum of the level-zero first families is `G₁`** (`G₂ = G₃ = 0` at `k = 0`, QED3.tex
31a47c5 l.11559–11561). -/
theorem sum_levelZeroFirstFamily {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    ∑ i, levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ =
      levelZeroFirstFamily (sc := sc) γ w ρ p q Zf 0 X σ := by
  have h1 : levelZeroFirstFamily (sc := sc) γ w ρ p q Zf 1 X σ = 0 := by
    simp [levelZeroFirstFamily]
  have h2 : levelZeroFirstFamily (sc := sc) γ w ρ p q Zf 2 X σ = 0 := by
    simp [levelZeroFirstFamily]
  rw [Fin.sum_univ_three, h1, h2, add_zero, add_zero]

/-- **The level-zero first activity, stronger constant** (the bound of [NL1, eq:rgnl-E3-bound] at
`k = 0` with `4 c_X K₀` for the printed `8 c_X K₀`; QED3.tex 31a47c5 l.11818–11821, proof
l.11861 and l.11880–11887): at `k = 0` there is no `Ψ` and no substitution, `G₁ = 𝒱_0(Z(s'), □)`,
`G₂ = G₃ = 0` and `E_{≤3} = Loc G₁` (l.11559–11561). On the cubes `(ℤ/K)³`, `L K' = K`,
`s_c K = N`, with the chamber Dirac matrices, `w₃ = 6`, `0 ≤ ρ ≤ 1`, `0 < q ≤ 1` (`q = e_0`),
`0 ≤ ε ≤ 2`, the charge condition `96 M³ q^{1/4} ≤ 1` of eq:rgnl-fixed-smallness (`M = s_c`), a
photon field `Z(s')` entire in the photon parameters with `|Z(s')(b)| ≤ ½ q^{-ε/2}` on the
parameter polydisc (prop:rgnl-contour-domains, l.11295), `κ ≥ κ₀` and the radius condition
`R - 1 ≥ e^{(2L+1)³ κ + log 6 c_X}` (l.11242–11244): on every wall-connected `Y`,
`‖E_{≤3}(Y)‖_{h_0/2} ≤ 4 c_X K₀ q^{1/4-5ε} e^{-(κ-κ₀-1) d_M(Y)}`. The single-cube input is
`weightedCoeffNorm_levelZeroFirstFamily_zero_le_rpow` (`d_M(□) = 0`), the resummation
`Polymer.weightedCoeffNorm_firstActivity_le` with `B₀ = q^{1/4-5ε}`. -/
theorem weightedCoeffNorm_levelZeroFirstActivity_le_four
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] {L : ℕ} (hL : 0 < L) (hLK : L * K' = K)
    (hNK : sc * K = N) (hw : w (Fin.last 3) = 6) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ε κ R : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (h96 : 96 * (sc : ℝ) ^ 3 * q ^ (1 / 4 : ℝ) ≤ 1)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hZ : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ < R) →
      ∀ l, ‖Zf σ' l‖ ≤ q ^ (-ε / 2) / 2)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hκ : decay₀ ≤ κ) (hR' : Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
        (firstActivity 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id)
          (levelZeroFirstFamily chamberGamma w ρ p q Zf) Y) ≤
      4 * sizeConst * count₀ * q ^ (1 / 4 - 5 * ε) * Real.exp (-(κ - decay₀ - 1) * size K Y) := by
  have hw₁ : 0 < q ^ (-1 / 4 : ℝ) / 2 := by
    have := Real.rpow_pos_of_pos hq (-1 / 4 : ℝ)
    positivity
  have hw₂ : 0 < q ^ (-1 / 4 + ε) / 2 := by
    have := Real.rpow_pos_of_pos hq (-1 / 4 + ε)
    positivity
  have : Fact (∀ j : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1) :=
    ⟨fun j ↦ by
      generalize (ofLex j).1 = ξ
      rcases ξ with a | a
      exacts [hw₁, hw₂]⟩
  have hG : ∀ X ∈ 𝒳, ∀ s ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
        (∑ i, levelZeroFirstFamily chamberGamma w ρ p q Zf i X s) ≤
      q ^ (1 / 4 - 5 * ε) * Real.exp (-κ * (torusFreeTreeLength K X).toReal) := by
    intro X _ s hs
    rw [sum_levelZeroFirstFamily]
    by_cases hX : X.card = 1
    · obtain ⟨c₀, rfl⟩ := Finset.card_eq_one.1 hX
      have hsz : (torusFreeTreeLength K {c₀}).toReal = 0 := size_singleton c₀
      rw [hsz, mul_zero, Real.exp_zero, mul_one]
      refine weightedCoeffNorm_levelZeroFirstFamily_zero_le_rpow w ρ p q hNK hw hρ0 hρ1 hq hq1
        hε0 hε2 h96 Zf c₀ s (fun l _ ↦ ?_)
      have hs' : ∀ i, ‖s (.inl i)‖ < R := fun i ↦
        mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hs (.inl i))
      calc q * ‖Zf (fun i ↦ s (.inl i)) l‖ ≤ q * (q ^ (-ε / 2) / 2) :=
            mul_le_mul_of_nonneg_left (hZ _ hs' l) hq.le
        _ = q ^ (1 - ε / 2) / 2 := mul_rpow_neg_div_two_div_two hq ε
    · have h0 : levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf 0 X s = 0 := by
        simp [levelZeroFirstFamily, hX]
      rw [h0, weightedCoeffNorm_zero]
      have := Real.rpow_nonneg hq.le (1 / 4 - 5 * ε)
      positivity
  have hGd : ∀ i, ∀ X ∈ 𝒳, ∀ S, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ j,
      DifferentiableOn ℂ (fun t ↦ (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2)).ExteriorAlgebra.repr
          (levelZeroFirstFamily chamberGamma w ρ p q Zf i X (Function.update z j t)) S)
        (Metric.ball 0 R) := by
    intro i X _ S z _ j
    have hupd : Differentiable ℂ (Function.update z j) := fun t ↦
      (hasFDerivAt_update z t).differentiableAt
    exact ((differentiable_repr_levelZeroFirstFamily chamberGamma w ρ p q
      (differentiable_pi.2 hZf) i X S).comp hupd).differentiableOn
  exact Polymer.weightedCoeffNorm_firstActivity_le (K := K') (L := L) hL hLK
    (w := fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
    (w' := fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
    𝒳 h𝒳 (levelZeroFirstFamily chamberGamma w ρ p q Zf)
    (fun i X s ↦ levelZeroFirstFamily_mem_even w ρ p q chamberGamma Zf i X s) hGd
    (Real.rpow_nonneg hq.le _) hG (fun _ ↦ LinearMap.id) (fun _ _ ↦ le_rfl) hκ le_rfl hR' Y hY

/-- **[NL1, eq:rgnl-E3-bound] at `k = 0`** (prop:rgnl-finite-bounds, QED3.tex 31a47c5
l.11818–11821, at the level-zero first activity `E_{≤3} = Loc G₁`, l.11559–11561, with the
printed constant): under the hypotheses of `weightedCoeffNorm_levelZeroFirstActivity_le_four`,
`‖E_{≤3}(Y)‖_{h_0/2} ≤ 8 c_X K_pol e^{1/4-5ε} e^{-a₁ d_M(Y)}`, `a₁ = κ - κ₀ - 1`, `e = q`. -/
theorem weightedCoeffNorm_levelZeroFirstActivity_le
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] {L : ℕ} (hL : 0 < L) (hLK : L * K' = K)
    (hNK : sc * K = N) (hw : w (Fin.last 3) = 6) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {ε κ R : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2)
    (h96 : 96 * (sc : ℝ) ^ 3 * q ^ (1 / 4 : ℝ) ≤ 1)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hZ : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ < R) →
      ∀ l, ‖Zf σ' l‖ ≤ q ^ (-ε / 2) / 2)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hκ : decay₀ ≤ κ) (hR' : Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (q ^ (-1 / 4 : ℝ) / 2) (q ^ (-1 / 4 + ε) / 2) (ofLex j).1)
        (firstActivity 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id)
          (levelZeroFirstFamily chamberGamma w ρ p q Zf) Y) ≤
      8 * sizeConst * count₀ * q ^ (1 / 4 - 5 * ε) * Real.exp (-(κ - decay₀ - 1) * size K Y) := by
  refine (weightedCoeffNorm_levelZeroFirstActivity_le_four w ρ p q hL hLK hNK hw hρ0 hρ1 hq hq1
    hε0 hε2 h96 Zf hZf hZ 𝒳 h𝒳 hκ hR' Y hY).trans ?_
  have hc : 0 ≤ count₀ := by rw [count₀]; positivity
  have hs : 0 ≤ sizeConst := by rw [sizeConst]; norm_num
  have hr := Real.rpow_nonneg hq.le (1 / 4 - 5 * ε)
  have hx : 0 ≤ sizeConst * count₀ * q ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - decay₀ - 1) * size K Y) := by positivity
  linarith

end LevelZeroFirstActivity

section LevelZeroMassForm

variable {N K sc : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- `(e^{-1/4})² e^{3/4 - 8ε} = e^{1/4 - 8ε}`. -/
theorem rpow_neg_quarter_sq_mul_rpow {e : ℝ} (he : 0 < e) (ε : ℝ) :
    (e ^ (-1 / 4 : ℝ)) ^ 2 * e ^ (3 / 4 - 8 * ε) = e ^ (1 / 4 - 8 * ε) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
  congr 1
  push_cast
  ring

/-- **The level-zero mass form** ([NL1, prop:rgnl-finite-bounds], proof, QED3.tex 31a47c5
l.11835–11846 at `k = 0`, where `G₄ = 0` and `m' = m`, l.11579): the local terms
`I(X) = -[X = □] m' ⟨ψ̄, ψ⟩_□` of the level-zero finite activity (`localInteraction` at the
chamber measure `1/48` with no input activity, on the activity legs `ActivityLeg`) have
`‖I(□)‖_h ≤ 32 s_c³ e^{1/4-8ε}` on a single cube for `|m'| ≤ 8 e^{3/4-8ε}`, at most four spin
components and the ordinary weight `h_{0,1} = e^{-1/4}` (`‖⟨ψ̄, ψ⟩_□‖_{(w₁, w₂)} ≤ 4 M³ w₁²`,
l.11841–11846, `M = s_c`: at most `48 s_c³` chamber sites over `□`), and `I(X) = 0` on the other
polymers. Any Hölder weight `h₂ ≥ 0`. -/
theorem weightedCoeffNorm_levelZeroLocalInteraction_le [LinearOrder (ActivityLeg N sc s)]
    (hNK : sc * K = N) (hs4 : Fintype.card s ≤ 4) {e ε h₂ : ℝ} (he : 0 < e) (hh₂ : 0 ≤ h₂)
    {m' : ℂ} (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε)) (X : Finset (Fin 3 → ZMod K)) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) h₂ (ofLex j).1)
        (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) ≤
      if X.card = 1 then 32 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 8 * ε) else 0 := by
  have hw : 0 ≤ fun j : ActivityLeg N sc s ×ₗ Fin 2 ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ)) h₂ (ofLex j).1 := fun j ↦
    activityLegWeight_nonneg (Real.rpow_nonneg he.le _) hh₂ _
  refine (weightedCoeffNorm_localInteraction_le
    (cube := fun x : ChamberSite N ↦ cubeIndex sc K x.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1)) hw (h := e ^ (-1 / 4 : ℝ)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by norm_num) m' 0 X).trans ?_
  rw [Pi.zero_apply, weightedCoeffNorm_zero, zero_add]
  split_ifs with hX
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hX
    have hV := polymerVolume_cubeIndex_singleton_le hNK (ν := 1 / 48) (M := (sc : ℝ))
      (by norm_num) (by ring) c
    have hs4' : (Fintype.card s : ℝ) ≤ 4 := by exact_mod_cast hs4
    have hV0 : 0 ≤ polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) (1 / 48) {c} :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    calc ‖m'‖ * (polymerVolume (fun x : ChamberSite N ↦ cubeIndex sc K x.1) (1 / 48) {c} *
          (e ^ (-1 / 4 : ℝ)) ^ 2 * Fintype.card s)
        ≤ 8 * e ^ (3 / 4 - 8 * ε) * ((sc : ℝ) ^ 3 * (e ^ (-1 / 4 : ℝ)) ^ 2 * 4) :=
          mul_le_mul hm' (mul_le_mul (mul_le_mul_of_nonneg_right hV (sq_nonneg _)) hs4'
            (Nat.cast_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)))
            (mul_nonneg (mul_nonneg hV0 (sq_nonneg _)) (Nat.cast_nonneg _)) (by positivity)
      _ = 32 * (sc : ℝ) ^ 3 * ((e ^ (-1 / 4 : ℝ)) ^ 2 * e ^ (3 / 4 - 8 * ε)) := by ring
      _ = 32 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 8 * ε) := by rw [rpow_neg_quarter_sq_mul_rpow he]
  · exact le_rfl

/-- **The input `hyI` of the second localization at `k = 0`** ([NL1, prop:rgnl-finite-bounds],
proof, QED3.tex 31a47c5 l.11897–11905 at `k = 0`; the premise `hyI` of
`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl` with κ = `ActivityLeg` and `w₂ = h_0`):
under the hypotheses of `weightedCoeffNorm_levelZeroLocalInteraction_le`, at the printed weights
`h_0 = (e^{-1/4}, e^{-1/4+ε})`, `‖I(X)‖_{h_0} ≤ (12 e^{1/4-7ε} + 32 M³ e^{1/4-8ε})
e^{-(κ - κ₀ - 1) d_M(X)}` for every `κ` (`M = s_c`; `d_M(□) = 0`; at `k = 0` there is no input
activity, so the `12 e^{1/4-7ε}` of `𝓔^r` is room). The spin type of the source,
`Fin 2 ⊕ Fin 2`, has four components. -/
theorem weightedCoeffNorm_levelZeroLocalInteraction_le_secondInput
    [LinearOrder (ActivityLeg N sc s)] (hNK : sc * K = N) (hs4 : Fintype.card s ≤ 4)
    {e ε κ : ℝ} (he : 0 < e) {m' : ℂ} (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (X : Finset (Fin 3 → ZMod K)) :
    weightedCoeffNorm (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2))
        (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex j).1)
        (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X) ≤
      (12 * e ^ (1 / 4 - 7 * ε) + 32 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 8 * ε)) *
        Real.exp (-(κ - decay₀ - 1) * (EuclideanSpace.torusFreeTreeLength K X).toReal) := by
  refine (weightedCoeffNorm_levelZeroLocalInteraction_le hNK hs4 he
    (Real.rpow_nonneg he.le _) hm' X).trans ?_
  have h12 : 0 ≤ 12 * e ^ (1 / 4 - 7 * ε) := by
    have := Real.rpow_nonneg he.le (1 / 4 - 7 * ε)
    positivity
  have h32 : 0 ≤ 32 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 8 * ε) := by
    have := Real.rpow_nonneg he.le (1 / 4 - 8 * ε)
    positivity
  split_ifs with hX
  · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hX
    have hs0 : (EuclideanSpace.torusFreeTreeLength K {c}).toReal = 0 := size_singleton c
    rw [hs0, mul_zero, Real.exp_zero, mul_one]
    linarith
  · exact mul_nonneg (add_nonneg h12 h32) (Real.exp_pos _).le

/-- **The mass bound of the level-zero data is satisfiable with `m' ≠ 0`**: the printed bound
`|m'| ≤ 8 e^{3/4-8ε}` holds at `m' = 8 e^{3/4-8ε} ≠ 0` (witness of the premise `hm'`). -/
theorem exists_ne_zero_norm_le_levelZeroMass {e : ℝ} (he : 0 < e) (ε : ℝ) :
    ∃ m' : ℂ, m' ≠ 0 ∧ ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) := by
  have hp : (0 : ℝ) < 8 * e ^ (3 / 4 - 8 * ε) := by
    have := Real.rpow_pos_of_pos he (3 / 4 - 8 * ε)
    positivity
  refine ⟨((8 * e ^ (3 / 4 - 8 * ε) : ℝ) : ℂ), by exact_mod_cast hp.ne', le_of_eq ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]

end LevelZeroMassForm

section LevelZeroWBound

/-- **The columns of an evaluation matrix**: an ordinary leg reads a row of `H` and a Hölder leg
a row of `δ H` (`evalMatrix H δ = fromCols Hᵀ (δ H)ᵀ`), so the column sums are bounded by the row
sums of `H` and `δ H`. -/
theorem _root_.AffineSignedPerm.sum_norm_evalMatrix_apply_le {C V Q : Type*} [Fintype C]
    [Fintype V] (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) {c : ℝ} (hH : ∀ a, ∑ j, ‖H a j‖ ≤ c)
    (hδH : ∀ q, ∑ j, ‖(δ * H) q j‖ ≤ c) (i : C ⊕ Q) : ∑ k, ‖evalMatrix H δ k i‖ ≤ c := by
  rcases i with a | q
  · simpa only [evalMatrix_apply_inl] using hH a
  · simpa only [evalMatrix, fromCols_apply_inr, transpose_apply] using hδH q

/-- `w_W = √48 ≤ 7` (QED3.tex 31a47c5 l.11814: "`w_W ≤ 7`"). -/
theorem sqrt_fortyEight_le_seven : Real.sqrt 48 ≤ 7 := by
  rw [show (7 : ℝ) = Real.sqrt 49 by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

variable {N K sc : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The rows of `H_0(s) G` on the polydisc** (QED3.tex 31a47c5 l.7849–7853, l.7874–7877: the
multiplier `H_0(s)` has sup norm at most `M^{8 α₀}`): at `M ≥ L²`, `L ≥ 5`, `R ≥ 1` and
`‖s_□‖ ≤ R`, if the rows of `G` are at most `c` then those of `H_0(s) G` are at most `R⁸ c`. -/
theorem sum_norm_levelZeroDiagonal_mul_apply_le {L : ℕ} (hN : sc * K = N) (hL : 5 ≤ L)
    (hM : L ^ 2 ≤ sc) {R : ℝ} (hR : 1 ≤ R) {t : (Fin 3 → ZMod K) → ℂ} (ht : ∀ a, ‖t a‖ ≤ R)
    (G : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ) {c : ℝ}
    (hG : ∀ x, ∑ x', ‖G x x'‖ ≤ c) (x : ChamberSite N × s) :
    ∑ x', ‖((levelZeroDiagonal (s := s) sc K L t :
      Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ) * G) x x'‖ ≤ R ^ 8 * c := by
  have hd := norm_levelZeroDiagonal_apply_le_pow_eight (s := s) hN hL hM hR ht x x
  rw [levelZeroDiagonal, diagonal_apply_eq] at hd
  simp only [levelZeroDiagonal, diagonal_mul, norm_mul]
  rw [← Finset.mul_sum]
  exact mul_le_mul hd (hG x) (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)

/-- **The rows of `H_0(s)` on the polydisc**: at most `R⁸` (`‖H_0(s)‖_{∞→∞} ≤ M^{8 α₀}`,
QED3.tex 31a47c5 l.7849–7853). -/
theorem sum_norm_levelZeroDiagonal_apply_le {L : ℕ} (hN : sc * K = N) (hL : 5 ≤ L)
    (hM : L ^ 2 ≤ sc) {R : ℝ} (hR : 1 ≤ R) {t : (Fin 3 → ZMod K) → ℂ} (ht : ∀ a, ‖t a‖ ≤ R)
    (x : ChamberSite N × s) :
    ∑ x', ‖levelZeroDiagonal (s := s) sc K L t x x'‖ ≤ R ^ 8 := by
  have h1 : ∀ y : ChamberSite N × s,
      ∑ y', ‖(1 : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ) y y'‖ ≤ 1 := fun y ↦ by
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by rw [one_apply_ne (Ne.symm hy'), norm_zero])
      (fun h ↦ absurd (mem_univ y) h), one_apply_eq, norm_one]
  have h := sum_norm_levelZeroDiagonal_mul_apply_le hN hL hM hR ht _ h1 x
  rwa [Matrix.mul_one, mul_one] at h

omit [NeZero N] in
/-- **The long pairs of level zero** (QED3.tex 31a47c5 l.11806–11807: "a long pair, `d_X ≥ 1`, has
its Hölder quotient bounded by four times the ordinary sup norm. At level zero every pair is
long"): for `α ≥ 0` the scale `max(d, 1)^α` is at least one, and for `|Im B| ≤ θ₁`,
`3 |q| s_c θ₁ ≤ 1` the transports `U_{±B}` of the Hölder pairs are at most `3`. -/
theorem levelZero_holderPair_long {q α θ₁ : ℝ} (hα : 0 ≤ α) (hθ₁ : 0 ≤ θ₁)
    {Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hB : ∀ l, |(Bl l).im| ≤ θ₁)
    (hq : |q| * (3 * sc * θ₁) ≤ 1) (x : HolderPair N sc) :
    1 ≤ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α ∧
      ‖pairTransport q Bl x.1.1.1 x.1.2.1‖ ≤ 3 ∧ ‖pairTransport q (-Bl) x.1.1.1 x.1.2.1‖ ≤ 3 :=
  ⟨Real.one_le_rpow (le_max_right _ _) hα,
    norm_pairTransport_le_three hθ₁ hB x.2.2 (by simpa using hq),
    norm_pairTransport_le_three hθ₁ (fun l ↦ by simpa using hB l) x.2.2 (by simpa using hq)⟩

/-- **The barred rows of eq:rgnl-W-bound at `k = 0`** ([NL1, §5.3], QED3.tex 31a47c5
l.11795–11796 and l.11804–11809, 11814 at `k = 0`; the premise `hWb` of
`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl`): for `‖s''_□‖ ≤ R`, `R ≥ 1`, `M ≥ L²`,
`L ≥ 5` (`M = s_c`), `α ≥ 0`, `|Im B| ≤ θ₁` and `3 |q| s_c θ₁ ≤ 1`, every column of
`W̄_0^#(s'', B) = H̄_0^#(s'', B)` (`barLevelZeroFluctuationField`) has
`w_W ∑ |·| ≤ 28 R⁸`: the rows of `H_0` are at most `R⁸`, every pair is long at level zero, so the
Hölder rows are at most four times that (`Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul`),
and `w_W = √48 ≤ 7`. -/
theorem sum_norm_barLevelZeroFluctuationField_le {L : ℕ} (hN : sc * K = N) (hL : 5 ≤ L)
    (hM : L ^ 2 ≤ sc) {R : ℝ} (hR : 1 ≤ R) {q α θ₁ : ℝ} (hα : 0 ≤ α) (hθ₁ : 0 ≤ θ₁)
    {Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hB : ∀ l, |(Bl l).im| ≤ θ₁)
    (hq : |q| * (3 * sc * θ₁) ≤ 1) {s'' : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s'' a‖ ≤ R)
    (i : ActivityLeg N sc s) :
    Real.sqrt 48 * ∑ k, ‖barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl s'' k i‖ ≤
      28 * R ^ 8 := by
  have hH := sum_norm_levelZeroDiagonal_apply_le (s := s) hN hL hM hR hs
  have h8 : 0 ≤ R ^ 8 := pow_nonneg (zero_le_one.trans hR) 8
  obtain ⟨-, hδ4, -, -⟩ := Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul (s := s)
    (levelZeroDiagonal (s := s) sc K L s'') (levelZeroDiagonal (s := s) sc K L s'')
    (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
    (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1) (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)
    (fun _ ↦ False) hH hH (fun _ h ↦ h.elim) fun x _ ↦
      ⟨(levelZero_holderPair_long hα hθ₁ hB hq x).1, (levelZero_holderPair_long hα hθ₁ hB hq x).2.2,
        (levelZero_holderPair_long hα hθ₁ hB hq x).2.2⟩
  have hcol := AffineSignedPerm.sum_norm_evalMatrix_apply_le
    (levelZeroDiagonal (s := s) sc K L s'')
    (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
      (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)) (c := 4 * R ^ 8)
    (fun a ↦ (hH a).trans (le_mul_of_one_le_left h8 (by norm_num))) hδ4 i
  calc Real.sqrt 48 * ∑ k, ‖barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl s'' k i‖
      ≤ 7 * (4 * R ^ 8) :=
        mul_le_mul sqrt_fortyEight_le_seven hcol (sum_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
    _ = 28 * R ^ 8 := by ring

/-- **eq:rgnl-W-bound at `k = 0`, from the rows of `Γ_0`** ([NL1, §5.3], QED3.tex 31a47c5
l.11795–11796 and l.11804–11814 at `k = 0`; reduction of the premise `hW` of
`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl` to the row bound `|Γ_0|_{1,∞} ≤ C_Γ`,
whose instance is `AffineSignedPerm.exists_sum_norm_levelZeroCovariance_apply_le` and whose
composite is `exists_sum_norm_levelZeroFluctuationField_le`): under the hypotheses of
`sum_norm_barLevelZeroFluctuationField_le`, if the rows of `Γ_0(s'', B)` (at the link field
`e^{iqB}` and the phases `e^{iqτB}`) are at most `C_Γ`, every column of
`W_0^#(s'', B) = H_0^#(s'', B) Γ̃_0(s'', B)` (`levelZeroFluctuationField`) has
`w_W ∑ |·| ≤ 28 R⁸ C_Γ` (submultiplicativity, long pairs, `w_W ≤ 7`). -/
theorem sum_norm_levelZeroFluctuationField_le_of_rows [NeZero K] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ)) {L : ℕ} (hN : sc * K = N) (hL : 5 ≤ L)
    (hM : L ^ 2 ≤ sc) {R : ℝ} (hR : 1 ≤ R) {q α θ₁ : ℝ} (hα : 0 ≤ α) (hθ₁ : 0 ≤ θ₁)
    {Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hB : ∀ l, |(Bl l).im| ≤ θ₁)
    (hq : |q| * (3 * sc * θ₁) ≤ 1) {s'' : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s'' a‖ ≤ R)
    {CΓ : ℝ} (hΓ : ∀ x, ∑ x', ‖levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
      (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s''
        x x'‖ ≤ CΓ) (i : ActivityLeg N sc s) :
    Real.sqrt 48 * ∑ k, ‖levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl s'' k i‖ ≤
      28 * R ^ 8 * CΓ := by
  have hH := sum_norm_levelZeroDiagonal_mul_apply_le (s := s) hN hL hM hR hs _ hΓ
  have hC : 0 ≤ CΓ := by
    obtain ⟨a⟩ : Nonempty (ChamberSite N × s) := by
      rcases i with a | ⟨x, σ⟩
      · exact ⟨a⟩
      · exact ⟨(x.1.1, σ)⟩
    exact (sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hΓ a)
  have h8 : 0 ≤ R ^ 8 * CΓ := mul_nonneg (pow_nonneg (zero_le_one.trans hR) 8) hC
  obtain ⟨-, hδ4, -, -⟩ := Matrix.sum_norm_holderQuotient_mul_rows_le_four_mul (s := s)
    (levelZeroDiagonal (s := s) sc K L s'' * levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'')
    (levelZeroDiagonal (s := s) sc K L s'' * levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'')
    (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
    (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)
    (fun _ ↦ False) hH hH (fun _ h ↦ h.elim) fun x _ ↦
      ⟨(levelZero_holderPair_long hα hθ₁ hB hq x).1, (levelZero_holderPair_long hα hθ₁ hB hq x).2.1,
        (levelZero_holderPair_long hα hθ₁ hB hq x).2.1⟩
  have hcol := AffineSignedPerm.sum_norm_evalMatrix_apply_le
    (levelZeroDiagonal (s := s) sc K L s'' * levelZeroCovariance γ w ρ p β ℓ
      (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours s'')
    (holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
      (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)) (c := 4 * (R ^ 8 * CΓ))
    (fun a ↦ (hH a).trans (le_mul_of_one_le_left h8 (by norm_num))) hδ4 i
  calc Real.sqrt 48 * ∑ k, ‖levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl s'' k i‖
      ≤ 7 * (4 * (R ^ 8 * CΓ)) :=
        mul_le_mul sqrt_fortyEight_le_seven hcol (sum_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
    _ = 28 * R ^ 8 * CΓ := by ring

/-- **eq:rgnl-W-bound at `k = 0`** ([NL1, §5.3], QED3.tex 31a47c5 l.11795–11796, proof
l.11804–11814 at `k = 0`; the premise `hW` of
`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl` on the polydisc `‖s''_□‖ ≤ R`): there are
constants `G₀`, `C_V`, `C_C` (those of
`AffineSignedPerm.exists_sum_norm_levelZeroCovariance_apply_le`, uniform in `γ₅`) such that at
FBM1's level-zero data — aligned `L`-blocks of side `ℓ`, cubes of side `s_c > 4ℓ` with
`M = s_c ≥ L²`, `L ≥ 5`, `R ≥ 1`, `2⁵ R²⁷ C_C G₀ ≤ s_c`, the link field `e^{iqB}` and its inverse
within `δ` of pure gauges `dg_k` on the enlarged cubes, the phases `e^{iqτB}` of `P_L` with
block ratios within `2δ` of those of `g_k`, external bond phases and block ratios at most `c`,
`C_V δ G₀ ≤ 1/2`, `|Im B| ≤ θ₁`, `3 |q| s_c θ₁ ≤ 1`, `α ≥ 0` — every column of
`W_0^#(s'', B)` has `w_W ∑ |·| ≤ 28 R⁸ · 2⁵ R²⁷ G₀`. This is the printed `C_W = 28 C_w² c_γ`
at the level-zero constants `C_w ≥ R⁸` (`|H_0| ≤ M^{8α₀}`, `R = M^{α₀}`) and
`C_w c_γ ≥ 2⁵ R²⁷ G₀` (`|Γ_0|_{1,∞} ≤ 32 a' M^{27 α₀}`, `a' = G₀`). -/
theorem exists_sum_norm_levelZeroFluctuationField_le (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin 3 → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) → 3 * sc + ℓ ≤ N →
      4 * ℓ < sc → ∀ L : ℕ, 5 ≤ L → L ^ 2 ≤ sc → ∀ R : ℝ, 1 ≤ R →
      (2 : ℝ) ^ 5 * R ^ 27 * CC * G₀ ≤ sc →
      ∀ (q α θ₁ : ℝ), 0 ≤ α → 0 ≤ θ₁ → |q| * (3 * sc * θ₁) ≤ 1 →
      ∀ (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
        (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ), (∀ l, |(Bl l).im| ≤ θ₁) →
      ∀ (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖expLinkC q (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (x, μ)) -
            gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(expLinkC q (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin 3 → ZMod N) × SignedPerm (Fin 3), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((expPhaseC q τ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v)⁻¹ : ℂˣ) : ℂ) *
              expPhaseC q τ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v' -
            starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) x
        (Fin.last 3)‖ ≤ c) →
      (∀ v v' : (Fin 3 → ZMod N) × SignedPerm (Fin 3), β v.1 = β v'.1 →
        ‖(((expPhaseC q τ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v)⁻¹ : ℂˣ) : ℂ) *
          expPhaseC q τ (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ s'' : (Fin 3 → ZMod K) → ℂ, (∀ a, ‖s'' a‖ ≤ R) → ∀ i : ActivityLeg N sc s,
        Real.sqrt 48 * ∑ k, ‖levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L Bl s'' k i‖ ≤
          28 * R ^ 8 * (2 ^ 5 * R ^ 27 * G₀) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    AffineSignedPerm.exists_sum_norm_levelZeroCovariance_apply_le γ w ρ (by norm_num) hγ hγγ hρ hw0
      ℓ hbL hc
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβT m hm sc K _ hNK hdvd
    hodd hN3 hsc L hL hM R hR hRM q α θ₁ hα hθ₁ hqθ τ Bl hB g δ hδ hu hφL hcu hcφ hsmall s'' hs i ↦
    ?_⟩
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦ by
    simpa using card_cubeNeighbours_le k
  have hΓ0 := H Γ hΓ hΓΓ hanti N p hp β hβT m hm sc K hNK hdvd hodd hN3 hsc (Fin 3 → ZMod K)
    cubeNeighbours 27 hX' R hR hRM _ _ g δ hδ hu hφL hcu hcφ hsmall s'' hs
  exact sum_norm_levelZeroFluctuationField_le_of_rows γ w ρ p β ℓ m Γ bL τ hNK hL hM hR hα hθ₁ hB
    hqθ hs hΓ0 i

end LevelZeroWBound

section LevelZeroSecondShift

/-- **The weights of the second localization at `k = 0`** ([NL1, prop:rgnl-finite-bounds], proof,
QED3.tex 31a47c5 l.11889–11896 at `k = 0`; the premises `h₁`, `h₂` of
`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl` on the activity legs): with
`C_W = 28 C_w² c_γ` (l.11781), the printed `112 C_w² c_γ e^{2ε} ≤ 3` (eq:rgnl-fixed-smallness,
l.11259) gives `r₄ C_W ≤ ¾ h_{0,2}` and, with `r₄ ≥ 3`, `C_W ≤ ¼ h_{0,2}`
(`contourRadius₄_mul_le`). The bound `r₄ = e^{-1/4+3ε} ≥ 88 ≥ 3`, i.e. `3 e^{1/4-3ε} ≤ 1`, is
`contourRadii_le` under the printed `88 M³ e^{1/4-6ε} ≤ 1` (l.11258) with `M ≥ 1`, `0 < e ≤ 1`,
`0 ≤ ε ≤ 1/200` (proof of prop:rgnl-contour-domains, l.11348–11351; its statement prints only
`r₄ ≥ 2`, l.11299); l.11890–11892 cite only the first condition. Since `h_{0,2} ≤ h_{0,1}`
(`e ≤ 1`, `ε ≥ 0`), adding `W_0^#` maps the weights `h_0/4` of the legs to `h_0/2` at `t = 1` and
to `h_0` on `|t| = r₄`. -/
theorem levelZero_secondShift_weights_le {N sc : ℕ} {s : Type*} {e ε M Cw cγ : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hCW : 0 ≤ 28 * Cw ^ 2 * cγ)
    (h112 : 112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3) :
    (∀ j : ActivityLeg N sc s ×ₗ Fin 2,
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 +
          1 * (28 * Cw ^ 2 * cγ) ≤
        activityLegWeight (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2) (ofLex j).1) ∧
    ∀ j : ActivityLeg N sc s ×ₗ Fin 2,
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 +
          contourRadius₄ e ε * (28 * Cw ^ 2 * cγ) ≤
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex j).1 := by
  obtain ⟨h88, -, -, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  obtain ⟨h34, h14⟩ := contourRadius₄_mul_le he hCW h112 (by linarith)
  have hle : e ^ (-1 / 4 + ε) ≤ e ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · generalize (ofLex j).1 = ξ
    rcases ξ with a | a
    · simp only [activityLegWeight, Sum.elim_inl]
      linarith
    · simp only [activityLegWeight, Sum.elim_inr]
      linarith
  · generalize (ofLex j).1 = ξ
    rcases ξ with a | a
    · simp only [activityLegWeight, Sum.elim_inl]
      linarith
    · simp only [activityLegWeight, Sum.elim_inr]
      linarith

end LevelZeroSecondShift

section LevelZeroWBoundDomain

open LatticeGauge.Abelian Parametrix EuclideanSpace Metric

/-- **The reference of a point of `R̃_0^- × 𝔛_0`** (the reference step of
`exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain`, QED3.tex 31a47c5
l.11580–11590 at `k = 0`): on the torus `(ℤ/L N')³` (written `L^0 L N'`) with the `L`-blocks, for
`ζ = (𝒜, 𝒞) ∈ R̃_0^- × 𝔛_0` with cubes of side `s_c` enlarged by `R ≥ 3 s_c / 2 + 3 L + 2`,
`θ₀ ≥ e^{-3/4+ε}` and `θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`, there are a real cell
connection `A₀` and local gauges `ν_k` with `|A₀ - dν_k| ≤ θ₀` on the links based in the
`L`-blocks meeting the enlarged cube of `k`, and `|𝒜 + 𝒞 - A₀| ≤ θ₁` on every cell
(`exists_firstFamilies_reference` at `n = L^0`, `t = 0`). -/
theorem exists_levelZeroReference_of_mem_splitGaugeDomain {L N' sc K M : ℕ} [NeZero L] [NeZero N']
    [NeZero K] {e ε θ R θ₀ θ₁ : ℝ} (he : 0 < e) (hr₁ : 1 < contourRadius₁ e ε) (hM : 0 < M)
    (hNK : sc * K = L ^ 0 * (L * N')) (hR : 3 * sc / 2 + 3 * L + 2 ≤ R)
    (hθ₀n : e ^ (-3 / 4 + ε) ≤ θ₀)
    (hθ₁n : e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁)
    {ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)}
    (hζ : ζ ∈ splitGaugeDomain (L ^ 0) (L * N') M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
      differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    ∃ (A₀ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℝ)
      (ν : (Fin 3 → ZMod K) → (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ),
      (∀ k x μ, (∃ x', torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') =
          torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) ∧
            x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + ZMod.torusCast _ (Pi.single μ 1)) - ν k x)| ≤ θ₀) ∧
      ∀ c, ‖(ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c) - (A₀ c : ℂ)‖ ≤ θ₁ := by
  have hn1 : ((L ^ 0 : ℕ) : ℝ) = 1 := by rw [pow_zero, Nat.cast_one]
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L N'
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hp : ∀ μ : Fin 3,
      ZMod.torusCast (L ^ 0 * (L * N')) (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have hβp := fun x ↦ hβ.exists_photonCube (NeZero.pos L) hp x
  have he2 : 0 < e ^ (-ε / 2) / 2 := div_pos (Real.rpow_pos_of_pos he _) two_pos
  refine (exists_firstFamilies_reference (n := L ^ 0) (Nc := L * N') (K := K) (L := L) he
    (isSplitGaugeRegular_of_mem_splitGaugeDomain hζ.1) hM hNK
      (by rw [hn1, div_one, mul_one]; linarith) _ hp).elim
      fun A₀ h ↦ h.elim fun ν h ↦ h.elim fun θ₀' h ↦ h.elim fun θ₁' h ↦ ?_
  have hθ₀le : θ₀' ≤ θ₀ := by
    have h' := h.2.2.1
    rw [hn1, mul_one] at h'
    exact h'.trans hθ₀n
  have hθ₁le : θ₁' ≤ θ₁ := by
    have h' := h.2.2.2.1
    rw [hn1, mul_one] at h'
    exact h'.trans hθ₁n
  refine ⟨A₀, ν, fun k x μ ⟨x', hx, hx'⟩ ↦ (h.2.1 k x μ ⟨x', (torusDist_le_of_block_eq hp hβp
    hx.symm).trans_eq (by push_cast; ring), hx'⟩).trans hθ₀le, fun c ↦ ?_⟩
  have h0 := h.2.2.2.2 (isDifferenceBounded_of_mem_differenceDomain hζ.2)
    (isLocallyRegular_zero he2.le he2.le he2.le) 0 (mem_ball_self (by linarith)) c
  rw [smul_zero, add_zero] at h0
  exact h0.trans hθ₁le

/-- **eq:rgnl-W-bound at `k = 0` at every point of `R̃_0^- × 𝔛_0`** ([NL1, §5.3], QED3.tex
31a47c5 l.11795–11796, proof l.11804–11814, at the connection pairs of prop:rgnl-finite-locality,
l.11580–11590; the premises `hW`, `hWb` of `Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl`
on the polydisc `‖s''_□‖ ≤ r`): with the constants `G₀`, `C_V`, `C_C` of
`exists_sum_norm_levelZeroFluctuationField_le` at `c = e` (uniform in `γ₅`), on the torus
`(ℤ/L N')³` (written `L^0 L N'`) with the link field `e^{iqB}`, the `L`-blocks, FBM1's phases
`e^{iqτ₁B}` of `P_L` and the block side `ℓ = L`, for cubes of side `s_c` (`2⁵ r²⁷ C_C G₀ ≤ s_c`,
`L² ≤ s_c`, `L ≥ 5`), `θ₀ ≥ e^{-3/4+ε}`, `θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4` with
`3 |q| s_c θ₁ ≤ 1` and `C_V |q| 3L(θ₀ + 2θ₁) G₀ ≤ 1/2`, at every `ζ = (𝒜, 𝒞) ∈ R̃_0^- × 𝔛_0`
and `B = 𝒜 + 𝒞`, every column of `W_0^#(s'', B)` has `w_W ∑ |·| ≤ 28 r⁸ · 2⁵ r²⁷ G₀` and every
column of `W̄_0^#(s'', B)` has `w_W ∑ |·| ≤ 28 r⁸`. The data hypotheses of the row bound (FBM1's
level-zero data near local pure gauges, `δ = |q| 3L(θ₀ + 2θ₁)`, `c = e`) are discharged by
`norm_sub_le_of_expLinkC_levelZeroData` at the reference of `ζ`
(`exists_levelZeroReference_of_mem_splitGaugeDomain`), and `|Im B| ≤ θ₁` since `A₀` is real. -/
theorem exists_sum_norm_levelZeroFluctuationField_le_splitGaugeDomain {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ (N' : ℕ) [NeZero N'] (m : ℝ), 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
      ∀ (q e ε θ R θ₀ θ₁ : ℝ) (M : ℕ), 0 < e → 1 < contourRadius₁ e ε → 0 < M →
      3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      |q| * (3 * sc * θ₁) ≤ 1 → CV * (|q| * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ α : ℝ, 0 ≤ α →
      ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * N') M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
          ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ s'' : (Fin 3 → ZMod K) → ℂ, (∀ a, ‖s'' a‖ ≤ r) →
      ∀ i : ActivityLeg (L ^ 0 * (L * N')) sc s,
        Real.sqrt 48 * ∑ k, ‖levelZeroFluctuationField γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L (ζ.1 + ζ.2) s'' k i‖ ≤
            28 * r ^ 8 * (2 ^ 5 * r ^ 27 * G₀) ∧
        Real.sqrt 48 * ∑ k, ‖barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2)
          s'' k i‖ ≤ 28 * r ^ 8 := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_sum_norm_levelZeroFluctuationField_le γ w ρ hγ hγγ hρ hw0 L hbL (Real.exp_pos 1).le
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti N' _ m hm sc K _ hNK hdvd hodd hN3 hsc
    hL5 hLsc r hr hrsc q e ε θ R θ₀ θ₁ M he hr₁ hM hR hθ₀n hθ₁n hqθ hsmall α hα ζ hζ s'' hs
    i ↦ ?_⟩
  refine (exists_levelZeroReference_of_mem_splitGaugeDomain (θ := θ) he hr₁ hM hNK hR hθ₀n hθ₁n
    hζ).elim fun A₀ h ↦ h.elim fun ν h ↦ ?_
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hθ₁0 : 0 ≤ θ₁ := (norm_nonneg _).trans (h.2 (linkEquiv (0, 0)))
  have hθ₀ : 0 ≤ θ₀ := (Real.rpow_pos_of_pos he _).le.trans hθ₀n
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L N'
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hb : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * N')), blockIndex L (ZMod.torusLift x) =
      ZMod.torusLift (torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) := fun x ↦ by
    have h := blockIndex_pow_succ_torusLift (L := L) (N' := N') 0 x
    rwa [zero_add, pow_one] at h
  have hc : ∀ z : Fin 3 → ℤ, torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
      (ZMod.torusCast (L ^ 0 * (L * N')) z)) = ZMod.torusCast N' (blockIndex L z) := fun z ↦ by
    have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := N') 0 z
    rwa [zero_add, pow_one] at h
  have hp : ∀ μ : Fin 3,
      ZMod.torusCast (L ^ 0 * (L * N')) (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have hL2 : (2 : ℝ) * L ≤ sc := by exact_mod_cast (by omega : 2 * L ≤ sc)
  have hqθ' : 2 * |q| * ((((2 : ℕ) : ℝ) + 1) * (L : ℝ) ^ 1 * θ₁) ≤ 1 := by
    rw [h3, pow_one]
    have : |q| * θ₁ * (2 * L) ≤ |q| * θ₁ * sc :=
      mul_le_mul_of_nonneg_left hL2 (mul_nonneg (abs_nonneg q) hθ₁0)
    linarith
  have hdat := norm_sub_le_of_expLinkC_levelZeroData (n := 2) (ZMod.torusCast (L ^ 0 * (L * N')))
    (β := fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) hL 1
    (lift := ZMod.torusLift) (ZMod.torusCast_torusLift _)
    (fun x x' hxx ↦ by rw [pow_one, hb, hb]; exact congrArg ZMod.torusLift hxx)
    (fun z x hzx ↦ by rw [pow_one] at hzx; rw [hc, hzx, hb, ZMod.torusCast_torusLift]) sc q A₀ ν
    h.1 (A := fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) h.2 hqθ'
  have hB : ∀ l, |((ζ.1 + ζ.2) l).im| ≤ θ₁ := fun l ↦ by
    have h' := h.2 (LatticeLink.equivCubicalCell l)
    rw [Equiv.symm_apply_apply] at h'
    have h'' := Complex.abs_im_le_norm ((ζ.1 + ζ.2) l - A₀ (LatticeLink.equivCubicalCell l))
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h''
    exact h''.trans h'
  have hδ : 0 ≤ |q| * ((((2 : ℕ) : ℝ) + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁)) :=
    mul_nonneg (abs_nonneg q) (mul_nonneg (by positivity) (by linarith))
  have hsmall' : CV * (|q| * ((((2 : ℕ) : ℝ) + 1) * (L : ℝ) ^ 1 * (θ₀ + 2 * θ₁))) * G₀ ≤
      1 / 2 := by
    rw [h3, pow_one]
    exact hsmall
  refine ⟨H Γ hΓ hΓΓ hanti (L ^ 0 * (L * N')) (ZMod.torusCast _) hp
    (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) hβ m hm sc K hNK hdvd hodd hN3
    hsc L hL5 hLsc r hr hrsc q α θ₁ hα hθ₁0 hqθ
    (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) (ζ.1 + ζ.2) hB
    (fun k y ↦ Circle.exp (q * ν k y)) _ hδ hdat.1 hdat.2.1 hdat.2.2.1
    (fun v v' _ ↦ hdat.2.2.2 v v') hsmall' s'' hs i, ?_⟩
  exact sum_norm_barLevelZeroFluctuationField_le hNK hL5 hLsc hr hα hθ₁0 hB hqθ hs i

/-- **The hypotheses of eq:rgnl-W-bound at `k = 0` hold together, with a nonzero field** (witness of
the hypotheses of `sum_norm_barLevelZeroFluctuationField_le` and
`exists_sum_norm_levelZeroFluctuationField_le` at the source's level-zero data): for every odd
`L ≥ 5`, all constants `G₀, C_V ≥ 0` and every `C_C` (in particular those of the spec), there
are an odd `j` with cubes of side `s_c = L j`, `K = 4`, `N' = 4j` on the torus `(ℤ/L N')³` (written
`L^0 L N'`), a charge `q > 0`, `θ₁ = 1`, a NONZERO connection `B` (the real constant `1`) and
local gauges `g_k` such that, with the source's torus data (`p = torusCast`, the `L`-blocks,
FBM1's phases at depth one), the radius `R = 1` and `c = e`, all of `sc K = N`, `L ∣ s_c`,
`s_c / L` odd, `3 s_c + L ≤ N`, `4L < s_c`, `L² ≤ s_c`, `2⁵ R²⁷ C_C G₀ ≤ s_c`, `θ₁ ≥ 0`,
`3 |q| s_c θ₁ ≤ 1`, `|Im B| ≤ θ₁`, the four data hypotheses (link field and inverse within `δ` of
the pure gauge, block ratios within `2δ`, external bond phases and phase ratios at most `e`) and
`C_V δ G₀ ≤ 1/2` hold. The data come from `norm_sub_le_of_expLinkC_levelZeroData` at `A₀ = 0`,
`ν = 0`, `θ₀ = 0`. -/
theorem exists_levelZeroFluctuationField_hypotheses (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) {G₀ CV : ℝ} (hG₀ : 0 ≤ G₀) (hCV : 0 ≤ CV) (CC : ℝ) :
    ∃ (j : ℕ) (_ : NeZero j), Odd j ∧
      (L * j) * 4 = L ^ 0 * (L * (4 * j)) ∧ L ∣ L * j ∧ Odd (L * j / L) ∧
      3 * (L * j) + L ≤ L ^ 0 * (L * (4 * j)) ∧ 4 * L < L * j ∧ L ^ 2 ≤ L * j ∧
      (2 : ℝ) ^ 5 * 1 ^ 27 * CC * G₀ ≤ ((L * j : ℕ) : ℝ) ∧
      ∃ (q θ₁ δ : ℝ) (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (4 * j)))) (Fin 3) → ℂ)
        (g : (Fin 3 → ZMod 4) → (Fin 3 → ZMod (L ^ 0 * (L * (4 * j)))) → Circle),
      Bl ≠ 0 ∧ 0 < q ∧ 0 ≤ θ₁ ∧ |q| * (3 * ((L * j : ℕ) : ℝ) * θ₁) ≤ 1 ∧
      (∀ l, |(Bl l).im| ≤ θ₁) ∧ 0 ≤ δ ∧
      (∀ k x μ, x ∈ cubeSites (L * j) 4 (cubeNeighbours k) →
        ‖expLinkC q (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (x, μ)) -
            gaugeLinkField (ZMod.torusCast _) (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(expLinkC q (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField (ZMod.torusCast _) (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤
              δ) ∧
      (∀ k, ∀ v v' : (Fin 3 → ZMod (L ^ 0 * (L * (4 * j)))) × SignedPerm (Fin 3),
        torusCoarse L (4 * j) (torusCoarse (L ^ 0) (L * (4 * j)) v.1) =
          torusCoarse L (4 * j) (torusCoarse (L ^ 0) (L * (4 * j)) v'.1) →
        v.1 ∈ cubeSites (L * j) 4 (cubeNeighbours k) →
        v'.1 ∈ cubeSites (L * j) 4 (cubeNeighbours k) →
          ‖(((expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift)
              (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v)⁻¹ : ℂˣ) : ℂ) *
              expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift)
                (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v' -
            starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) ∧
      (∀ x, ‖bondPhaseC (ZMod.torusCast _)
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) x (Fin.last 3)‖ ≤
          Real.exp 1) ∧
      (∀ v v' : (Fin 3 → ZMod (L ^ 0 * (L * (4 * j)))) × SignedPerm (Fin 3),
        ‖(((expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift)
            (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v)⁻¹ : ℂˣ) : ℂ) *
          expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift)
            (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) v'‖ ≤ Real.exp 1) ∧
      CV * δ * G₀ ≤ 1 / 2 := by
  set j : ℕ := 2 * (L + ⌈(2 : ℝ) ^ 5 * CC * G₀⌉₊) + 1 with hjdef
  have hj : Odd j := ⟨L + ⌈(2 : ℝ) ^ 5 * CC * G₀⌉₊, rfl⟩
  have hL0 : 0 < L := NeZero.pos L
  have hjL : 2 * L + 1 ≤ j := by omega
  have hLj : L ≤ L * j := Nat.le_mul_of_pos_right L (by omega)
  have hjC : (2 : ℝ) ^ 5 * CC * G₀ ≤ j := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ 5 * CC * G₀)
    have h2 : (⌈(2 : ℝ) ^ 5 * CC * G₀⌉₊ : ℝ) ≤ j := by
      rw [hjdef]
      push_cast
      have := (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
      linarith
    linarith
  have hjLj : (j : ℝ) ≤ ((L * j : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hL0)
  have : NeZero j := ⟨by omega⟩
  set sc : ℝ := ((L * j : ℕ) : ℝ) with hscdef
  have hsc0 : 0 ≤ sc := Nat.cast_nonneg _
  have hLsc : (2 : ℝ) * L ≤ sc := by
    rw [hscdef, Nat.cast_mul]
    have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  set D : ℝ := 3 * sc + 12 * L * CV * G₀ + 1 with hDdef
  have hD : 0 < D := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hCV) hG₀
    rw [hDdef]
    nlinarith
  have hq : |D⁻¹| = D⁻¹ := abs_of_pos (inv_pos.2 hD)
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hdat := norm_sub_le_of_expLinkC_levelZeroData (n := 2)
    (ZMod.torusCast (L ^ 0 * (L * (4 * j))))
    (β := fun x ↦ torusCoarse L (4 * j) (torusCoarse (L ^ 0) (L * (4 * j)) x)) hL 1
    (lift := ZMod.torusLift) (ZMod.torusCast_torusLift _)
    (fun x x' hxx ↦ by
      have h1 := blockIndex_pow_succ_torusLift (L := L) (N' := 4 * j) 0 x
      have h2 := blockIndex_pow_succ_torusLift (L := L) (N' := 4 * j) 0 x'
      rw [zero_add] at h1 h2
      rw [h1, h2]
      exact congrArg ZMod.torusLift hxx)
    (fun z x hzx ↦ by
      have h1 := torusCoarse_torusCoarse_torusCast (L := L) (N' := 4 * j) 0 z
      have h2 := blockIndex_pow_succ_torusLift (L := L) (N' := 4 * j) 0 x
      rw [zero_add] at h1 h2
      rw [h1, hzx, h2, ZMod.torusCast_torusLift])
    (L * j) D⁻¹ (fun _ ↦ 0) (fun _ _ ↦ 0) (K := 4) (θ₀ := 0)
    (fun _ _ _ _ ↦ by simp) (A := fun _ ↦ 1) (θ₁ := 1) (fun _ ↦ by simp) (by
      rw [h3, pow_one, hq, mul_one]
      rw [show 2 * D⁻¹ * (3 * L) = D⁻¹ * (6 * L) by ring, inv_mul_le_iff₀ hD, mul_one]
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hCV) hG₀
      rw [hDdef]
      nlinarith)
  refine ⟨j, inferInstance, hj, by ring, dvd_mul_right L j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left j hL0]
    exact hj
  · rw [pow_zero, one_mul]
    nlinarith
  · nlinarith [Nat.mul_le_mul_left L hjL, Nat.mul_le_mul_right L hL5]
  · rw [pow_two]
    exact Nat.mul_le_mul_left L (by omega)
  · rw [one_pow, mul_one]
    exact hjC.trans hjLj
  refine ⟨D⁻¹, 1, D⁻¹ * ((((2 : ℕ) : ℝ) + 1) * (L : ℝ) ^ 1 * (0 + 2 * 1)), fun _ ↦ 1,
    fun k y ↦ Circle.exp (D⁻¹ * (fun _ _ ↦ (0 : ℝ)) k y), fun h ↦ one_ne_zero (congrFun h
      (⟨0, 0⟩ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (4 * j)))) (Fin 3))), inv_pos.2 hD,
    zero_le_one, ?_, fun _ ↦ by simp, mul_nonneg (inv_pos.2 hD).le (by positivity), ?_, ?_, ?_,
    fun v v' ↦ hdat.2.2.2 v v', ?_⟩
  · rw [hq, mul_one, inv_mul_le_iff₀ hD, mul_one, hDdef]
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hCV) hG₀
    linarith
  · have h := hdat.1
    rw [hq] at h
    exact h
  · have h := hdat.2.1
    rw [hq] at h
    exact h
  · exact hdat.2.2.1
  · rw [h3, pow_one, show CV * (D⁻¹ * (3 * L * (0 + 2 * 1))) * G₀ = D⁻¹ * (6 * L * CV * G₀) by
      ring, inv_mul_le_iff₀ hD, hDdef]
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) hCV) hG₀
    nlinarith

end LevelZeroWBoundDomain

section LevelZeroActivityBound

open SimpleGraph EuclideanSpace Metric Localization LatticeGauge.Abelian Parametrix

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K']

/-- **The level-zero first activity is even**: `E_{≤3}(X) = Loc G₁ (X)` (no substitution at
`k = 0`) with `G₁` even (`levelZeroFirstFamily_mem_even`), and a localization of an even family is
even (`Localization.localize_mem`). -/
theorem firstActivity_levelZeroFirstFamily_mem_even {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (q : ℝ) [LinearOrder (ActivityLeg N sc s)] (L : ℕ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id)
        (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) := by
  unfold firstActivity
  exact Subalgebra.sum_mem _ fun i _ ↦ localize_mem _ _ _ _ X
    (S := (CliffordAlgebra.even (0 : QuadraticForm ℂ
      (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))).toSubmodule.toAddSubgroup)
    fun _ _ _ _ _ y _ ↦ levelZeroFirstFamily_mem_even w ρ p q γ Zf i _ y

omit [NeZero K] [NeZero K'] in
/-- **The level-zero local terms are even**: `I(X) = -[X = □] m' ⟨ψ̄, ψ⟩_□` is a combination of
products of two generators. -/
theorem levelZeroLocalInteraction_mem_even {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg N sc s)] (m' : ℂ) (X : Finset (Fin 3 → ZMod K)) :
    localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) := by
  rw [localInteraction]
  refine Subalgebra.sub_mem _ (Subalgebra.zero_mem _) ?_
  split_ifs
  · refine Subalgebra.smul_mem _ ?_ m'
    rw [diagBilin]
    exact Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.sum_mem _ fun β _ ↦
      Subalgebra.sum_mem _ fun β' _ ↦ Subalgebra.smul_mem _ (ι_mul_ι_mem_even _ _) _
  · exact Subalgebra.zero_mem _

/-- **eq:rgnl-F-bound at `k = 0`, from the bounds of the fluctuation field** (reduction of [NL1,
prop:rgnl-finite-bounds] eq:rgnl-F-bound at `k = 0`, QED3.tex 31a47c5 l.11822–11824, proof
l.11889–11909, to the column bounds `hW`, `hWb` of `W_0^#`, `W̄_0^#` on the polydisc and the
photon-field bound `hZ` of prop:rgnl-contour-domains; the instance at the source's data on
`R̃_0^- × 𝔛_0` is `exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain`): on the
cubes `(ℤ/K)³`, `L K' = K`, `s_c K = N`, with the chamber Dirac matrices, `w₃ = 6`, `0 ≤ ρ ≤ 1`,
the charge `0 < e ≤ 1` (`q = e`), `0 ≤ ε ≤ 1/200`, the printed conditions `96 M³ e^{1/4} ≤ 1`,
`88 M³ e^{1/4-6ε} ≤ 1` and `112 C_w² c_γ e^{2ε} ≤ 3` of eq:rgnl-fixed-smallness (l.11256,
l.11258, l.11259, `M = s_c`), `κ - κ₀ - 1 ≥ κ₀`, the parameter radius
`r - 1 ≥ e^{(2L+1)³ κ + log 6 c_X}` (l.11243–11244), `|m'| ≤ 8 e^{3/4-8ε}`, a photon field `Z(s')`
entire in the parameters with
`|Z(s')| ≤ ½ e^{-ε/2}` on the polydisc, and columns `w_W ∑ |W_0^#|, w_W ∑ |W̄_0^#| ≤ C_W =
28 C_w² c_γ` on the polydisc: on every wall-connected `Y`,
`‖F(Y)‖_{(h_0/4; w_W)} ≤ H_cl e^{-a₂ d_M(Y)}` with the printed `H_cl = 36 c_X² K₀² e^{1/4-5ε}`,
`a₂ = κ - 2κ₀ - 2`. At level zero `G₄ = 0` and `I(X)` is the mass form
(`weightedCoeffNorm_levelZeroLocalInteraction_le_secondInput`), `E_{≤3} = Loc G₁`
(`weightedCoeffNorm_levelZeroFirstActivity_le`), the weights are
`levelZero_secondShift_weights_le`, `F(Y)` is the second localization of the embedded first
activity (`localize_secondFamily_map_firstActivity`), and the resummation is
`Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl`. -/
theorem weightedCoeffNorm_levelZeroFiniteActivity_le_of_fluctuationField
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite N × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ)) (α : ℝ) {L : ℕ} (hL : 0 < L)
    (hLK : L * K' = K) (hNK : sc * K = N) (hw : w (Fin.last 3) = 6) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) {e ε κ r Cw cγ : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε)
    (hε' : ε ≤ 1 / 200) (h96 : 96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1)
    (h88 : 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hCW : 0 ≤ 28 * Cw ^ 2 * cγ)
    (h112 : 112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hZ : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ < r) →
      ∀ l, ‖Zf σ' l‖ ≤ e ^ (-ε / 2) / 2)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hκ : decay₀ ≤ κ - decay₀ - 1)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1)
    {m' : ℂ} (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (hW : ∀ s'' : (Fin 3 → ZMod K) → ℂ, s'' ∈ Set.univ.pi (fun _ ↦ ball (0 : ℂ) r) →
      ∀ i : ActivityLeg N sc (Fin 2 ⊕ Fin 2),
      Real.sqrt 48 * ∑ k, ‖levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ e α L
        (ζ.1 + ζ.2) s'' k i‖ ≤ 28 * Cw ^ 2 * cγ)
    (hWb : ∀ s'' : (Fin 3 → ZMod K) → ℂ, s'' ∈ Set.univ.pi (fun _ ↦ ball (0 : ℂ) r) →
      ∀ i : ActivityLeg N sc (Fin 2 ⊕ Fin 2),
      Real.sqrt 48 * ∑ k, ‖barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) e α L
        (ζ.1 + ζ.2) s'' k i‖ ≤ 28 * Cw ^ 2 * cγ)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
        (ofLex g))
      (levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ e α L m' Zf 𝒳 ζ Y) ≤
    36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := by
  have hsc1 : (1 : ℝ) ≤ sc := by
    have : sc ≠ 0 := fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hw4 : ∀ j : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 :=
    fun j ↦ by
      generalize (ofLex j).1 = ξ
      rcases ξ with a | a
      · exact div_pos (Real.rpow_pos_of_pos he _) four_pos
      · exact div_pos (Real.rpow_pos_of_pos he _) four_pos
  have : Fact (∀ g, 0 < Sum.elim (fun _ : (ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
      Real.sqrt 48) (fun j : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
      (ofLex g)) := ⟨fun g ↦ by
    rcases h : ofLex g with a | a
    · simp only [Sum.elim_inl]
      exact Real.sqrt_pos.2 (by norm_num)
    · simp only [Sum.elim_inr]
      exact hw4 a⟩
  obtain ⟨h₁, h₂⟩ := levelZero_secondShift_weights_le (N := N) (sc := sc) (s := Fin 2 ⊕ Fin 2)
    he he1 hε0 hε' hsc1 h88 hCW h112
  have hκ0 : decay₀ ≤ κ := by have := decay₀_nonneg; linarith
  have hF : levelZeroFiniteActivity chamberGamma w ρ p β ℓ m Γ bL τ e α L m' Zf 𝒳 ζ Y = _ :=
    (localize_secondFamily_map_firstActivity
      (ExteriorAlgebra.map (LinearMap.inr ℂ ((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))).toLinearMap 𝒳
      (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id)
      (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl) (levelZeroFirstFamily chamberGamma w ρ p e Zf) 𝒳
      (fun X ↦ X) (fun X P ↦ X ∪ P) (fun s'' ↦ (fluctuationShift (pairMap
        (levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ e α L (ζ.1 + ζ.2) s'')
        (barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) e α L (ζ.1 + ζ.2)
          s''))).toLinearMap)
      (fun X ↦ ExteriorAlgebra.map
        (LinearMap.inr ℂ ((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) Y).symm
  rw [hF]
  exact Polymer.weightedCoeffNorm_localize_secondFamily_le_Hcl
    (κ := ActivityLeg N sc (Fin 2 ⊕ Fin 2)) (V := ChamberSite N × (Fin 2 ⊕ Fin 2))
    (wW := Real.sqrt 48)
    (wt := fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
    (w₁ := fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2) (ofLex j).1)
    (w₂ := fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex j).1)
    (Real.sqrt_nonneg 48) (fun j ↦ (hw4 j).le) he he1 hε0 hε' hsc1 h88 𝒳 h𝒳
    (fun s'' ↦ levelZeroFluctuationField chamberGamma w ρ p β ℓ m Γ bL τ e α L (ζ.1 + ζ.2) s'')
    (fun s'' ↦ barLevelZeroFluctuationField (s := Fin 2 ⊕ Fin 2) (sc := sc) e α L (ζ.1 + ζ.2) s'')
    (fun k i ↦ (differentiable_levelZeroFluctuationField_apply chamberGamma w ρ p β ℓ m Γ bL τ e α
      L (ζ.1 + ζ.2) k i).differentiableOn)
    (fun k i ↦ (differentiable_barLevelZeroFluctuationField_apply e α L (ζ.1 + ζ.2) k
      i).differentiableOn) hW hWb h₁ h₂
    (fun X ↦ firstActivity 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id)
      (levelZeroFirstFamily chamberGamma w ρ p e Zf) X)
    (fun X ↦ localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
    (fun X ↦ firstActivity_levelZeroFirstFamily_mem_even chamberGamma w ρ p e L Zf 𝒳 X)
    (fun X ↦ levelZeroLocalInteraction_mem_even m' X)
    (fun X hX ↦ weightedCoeffNorm_levelZeroFirstActivity_le w ρ p e hL hLK hNK hw hρ0 hρ1 he he1
      hε0 (by linarith) h96 Zf hZf hZ 𝒳 h𝒳 hκ0 hR' X (h𝒳 X hX).2)
    (fun X _ ↦ weightedCoeffNorm_levelZeroLocalInteraction_le_secondInput (κ := κ) hNK
      (by simp) he hm' X) hκ hR' Y hY

/-- **eq:rgnl-F-bound at `k = 0` on `R̃_0^- × 𝔛_0`** ([NL1, prop:rgnl-finite-bounds] at `k = 0`,
QED3.tex 31a47c5 l.11822–11824, proof l.11889–11909, at the data of prop:rgnl-finite-locality,
l.11580–11590; reduction, NOT the source statement, to the photon box bound `hZbox` only — the
conclusion of `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` at `n = L^0`,
prop:rgnl-contour-domains l.11297–11300): with the constants `G₀`, `C_V`, `C_C` of
`exists_sum_norm_levelZeroFluctuationField_le_splitGaugeDomain` at the chamber Dirac matrices, on
the torus `(ℤ/L M K')³` (written `L^0 L M K'`) with the link field `e^{ieB}`, the `L`-blocks,
FBM1's phases at depth one and the block side `ℓ = L`, for cubes of side `s_c` (`s_c K = N`,
`L K' = K`, `L ≥ 5`, `L² ≤ s_c`, `2⁵ r²⁷ C_C G₀ ≤ s_c`), `w₃ = 6`, `0 < ρ ≤ 1`, the charge
`0 < e ≤ 1`, `0 ≤ ε ≤ 1/200`, `θ₀ ≥ e^{-3/4+ε}`, `θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`
with `3 e s_c θ₁ ≤ 1` and `C_V e 3L(θ₀ + 2θ₁) G₀ ≤ 1/2`, the printed `96 M³ e^{1/4} ≤ 1`,
`88 M³ e^{1/4-6ε} ≤ 1`, `112 C_w² c_γ e^{2ε} ≤ 3` (`M = s_c`), the fixed constants
`c_γ ≥ 1` (l.11241), `C_w ≥ r⁸` and `C_w c_γ ≥ 2⁵ r²⁷ G₀` (the level-zero rows of `H_0` and
`Γ_0`, l.11804–11814; with `r = M^{α₀}` the first follows from `C_w ≥ 4e^{2γ_w} M^{27α₀}`,
l.11242, the second from `c_γ ≥ 8 G₀`), `κ - κ₀ - 1 ≥ κ₀`, the parameter radius `r - 1 ≥ e^{(2L+1)³κ
+ log 6 c_X}` and
`|m'| ≤ 8 e^{3/4-8ε}`: at every `ζ ∈ R̃_0^- × 𝔛_0`, wall-connected `Y` and box point `z`, the
level-zero local term at the photon field `Z(s'; z)` has
`‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}`. The bounds `hW`, `hWb`
(eq:rgnl-W-bound) are `exists_sum_norm_levelZeroFluctuationField_le_splitGaugeDomain` with
`28 r⁸ · 2⁵ r²⁷ G₀ ≤ 28 C_w² c_γ`, `28 r⁸ ≤ 28 C_w² c_γ`. -/
theorem exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain (w : Fin 4 → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ}
    (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * (M * K')) → L * K' = K → L ∣ sc →
      Odd (sc / L) → 3 * sc + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
      w (Fin.last 3) = 6 → ρ ≤ 1 →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
      ∀ (e ε θ R θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
      1 < contourRadius₁ e ε → 3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      e * (3 * sc * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 → 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → decay₀ ≤ κ - decay₀ - 1 →
      Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
      ∀ α : ℝ, 0 ≤ α → ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected) →
      ∀ {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
        (p₀ θP : ℝ),
      (∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
        (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ,
          (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ 0) Set.univ θP (e ^ (-ε / 2) / 2)
            (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z σ')) →
      ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ Y : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected →
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
        weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
              sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
            (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
            (ofLex g))
          (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
          36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
            Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_sum_norm_levelZeroFluctuationField_le_splitGaugeDomain chamberGamma w ρ
      isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hρ hw0 L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ m hm sc K _ hNK hLK hdvd hodd
    hN3 hsc hL5 hLsc hw6 hρ1 r hr hrsc e ε θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ
    hsmall h96 h88 hcγ hCw hCwcγ h112 hκ hR' α hα m' hm' _ _ 𝒳 h𝒳 κb _ b p₀ θP hZbox ζ hζ Y hY
    z ↦ ?_⟩
  have hW := H Γ hΓ hΓΓ hanti (M * K') m hm sc K hNK hdvd hodd hN3 hsc hL5 hLsc r hr hrsc e e ε
    θ R θ₀ θ₁ M he hr₁ (NeZero.pos M) hR hθ₀n hθ₁n (by rwa [abs_of_pos he])
    (by rwa [abs_of_pos he]) α hα ζ hζ
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hCw0 : 0 ≤ Cw := (pow_nonneg hr0 8).trans hCw
  have hone : 1 ≤ Cw * cγ := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ hr).trans hCw) hcγ
  have hCW0 : 0 ≤ 28 * Cw ^ 2 * cγ := mul_nonneg (by positivity) (zero_le_one.trans hcγ)
  have hCW1 : 28 * r ^ 8 * (2 ^ 5 * r ^ 27 * G₀) ≤ 28 * Cw ^ 2 * cγ :=
    calc 28 * r ^ 8 * (2 ^ 5 * r ^ 27 * G₀) ≤ 28 * Cw * (Cw * cγ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCw (by norm_num)) hCwcγ
            (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr0 27)) hG₀)
            (mul_nonneg (by norm_num) hCw0)
      _ = 28 * Cw ^ 2 * cγ := by ring
  have hCW2 : 28 * r ^ 8 ≤ 28 * Cw ^ 2 * cγ :=
    calc 28 * r ^ 8 ≤ 28 * Cw * 1 := by linarith
      _ ≤ 28 * Cw * (Cw * cγ) := mul_le_mul_of_nonneg_left hone (by linarith)
      _ = 28 * Cw ^ 2 * cγ := by ring
  have hZ : ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ < r) →
      ∀ l, ‖weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b (fun c ↦ (z c : ℝ)) σ' l‖ ≤
        e ^ (-ε / 2) / 2 := fun σ' hσ' l ↦ by
    have h := (hZbox _ (fun c ↦ abs_le.2 (z c).2) σ' fun i ↦ (hσ' i).le).1 l.site
      (Set.mem_univ _) l.dir (Set.mem_univ _)
    have h1 : ((L ^ 0 : ℕ) : ℝ) = 1 := by rw [pow_zero, Nat.cast_one]
    rw [h1, one_mul] at h
    exact h
  exact weightedCoeffNorm_levelZeroFiniteActivity_le_of_fluctuationField w ρ _ _ L m Γ bL _ α
    (NeZero.pos L) hLK hNK hw6 hρ.le hρ1 he he1 hε0 hε' h96 h88 hCW0 h112 _
    (fun l ↦ differentiable_weakenedBasisFluctuation_apply 0 b _ l) hZ 𝒳 h𝒳 hκ hR' hm' ζ
    (fun s'' hs i ↦ ((hW s'' (fun a ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hs a)).le)
      i).1.trans hCW1))
    (fun s'' hs i ↦ ((hW s'' (fun a ↦ (mem_ball_zero_iff.1 (Set.mem_univ_pi.1 hs a)).le)
      i).2.trans hCW2)) Y hY

end LevelZeroActivityBound


section LevelZeroActivityBoundConsumers

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix

/-- **`E_0^#` is holomorphic on `R̃_0^- × 𝔛_0` without the premise `hFb`** (the analyticity of the
kernels of `E_0^#` used for the holomorphy clause of [NL1, prop:rgnl-scaled-correction] at
`k = 0`, QED3.tex 31a47c5 l.12579; alongside
`exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain`, whose premise `hFb`
(eq:rgnl-F-bound at `k = 0`) is discharged here by
`exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain`; reduction, NOT the source
statement, to the photon box bound `hZbox`, the conclusion of
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` at `n = L^0`): at the chamber
Dirac matrices, the source's torus data, the charge `q = e`, the old weights `h_0/4` (`hwl`) and
constants `G₀`, `C_V`, `C_C` (the larger of those of
`exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain` and of the `F`-bound),
under the conditions of the `F`-bound, `θ ≥ 0`, `κ ≥ 7κ₀ + 7` and `c_S e^{1/4-5ε} ≤ 1`, every
coefficient of `E_0^#(X; ζ)` is holomorphic on `R̃_0^- × 𝔛_0`
(`isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn`). -/
theorem exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain_of_photon
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L)
    {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * (M * K')) → L * K' = K → L ∣ sc →
      Odd (sc / L) → 3 * sc + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
      w (Fin.last 3) = 6 → ρ ≤ 1 →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
      ∀ (e ε θ R θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
      1 < contourRadius₁ e ε → 0 ≤ θ → 3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      e * (3 * sc * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 → 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → 7 * decay₀ + 7 ≤ κ →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
      ∀ α : ℝ, 0 ≤ α → ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected) →
      ∀ {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
        (p₀ : ℝ) [Fact (0 < p₀)]
        (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
        [Fact (∀ j, 0 < wl j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
      ∀ θP : ℝ,
      (∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
        (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ,
          (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ 0) Set.univ θP (e ^ (-ε / 2) / 2)
            (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
              (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b z σ')) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod K))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
      ∀ {Λ : Finset (Finset (Fin 3 → ZMod K))}, (∀ Y, Y ∈ Λ ↔
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
      IsAnalyticOn (splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
        levelZeroFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α m'
          𝒳 b p₀ wl 𝒴 Λ X ζ := by
  obtain ⟨G₁, hG₁, CV₁, hCV₁, CC₁, hCC₁, H₁⟩ :=
    exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain chamberGamma w ρ
      isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hρ hw0 L hL hbL
  obtain ⟨G₂, hG₂, CV₂, hCV₂, CC₂, hCC₂, H₂⟩ :=
    exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain w ρ hρ hw0 L hL hbL
  refine ⟨max G₁ G₂, le_max_of_le_left hG₁, max CV₁ CV₂, le_max_of_le_left hCV₁, max CC₁ CC₂,
    le_max_of_le_left hCC₁, fun Γ hΓ hΓΓ hanti M K' _ _ m hm sc K _ hNK hLK hdvd hodd hN3 hsc hL5
    hLsc hw6 hρ1 r hr hrsc e ε θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hθ hR hθ₀n hθ₁n hqθ hsmall
    h96 h88 hcγ hCw hCwcγ h112 hκ hcS hR' α hα m' hm' _ _ 𝒳 h𝒳 κb _ b p₀ _ wl _ _ hwl θP hZbox
    𝒴 h𝒴 Λ hΛ ↦ ?_⟩
  have h2r : (0 : ℝ) ≤ 2 ^ 5 * r ^ 27 :=
    mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hr) 27)
  have h2r1 : (2 : ℝ) ^ 5 ≤ 2 ^ 5 * r ^ 27 := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr)
  have hθ₀0 : 0 ≤ θ₀ := (Real.rpow_pos_of_pos he _).le.trans hθ₀n
  have hθ₁0 : 0 ≤ θ₁ := by
    have := Real.rpow_pos_of_pos he (-3 / 4 + ε)
    have := Real.rpow_pos_of_pos he (-1 + 2 * ε)
    have := Real.rpow_pos_of_pos he (-3 / 4 + 4 * ε)
    linarith
  have hx : 0 ≤ e * (3 * L * (θ₀ + 2 * θ₁)) :=
    mul_nonneg he.le (mul_nonneg (by positivity) (by linarith))
  have hsmall₁ : CV₁ * (|e| * (3 * L * (θ₀ + 2 * θ₁))) * G₁ ≤ 1 / 2 := by
    rw [abs_of_pos he]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) (le_max_left _ _) hG₁
      (mul_nonneg (le_max_of_le_left hCV₁) hx)).trans hsmall
  have hsmall₂ : CV₂ * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₂ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hx) (le_max_right _ _) hG₂
      (mul_nonneg (le_max_of_le_left hCV₁) hx)).trans hsmall
  have hrsc₂ : (2 : ℝ) ^ 5 * r ^ 27 * CC₂ * G₂ ≤ sc :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) h2r) (le_max_right _ _) hG₂
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hrsc
  have hMc₁ : (2 : ℝ) ^ 5 * CC₁ * G₁ ≤ sc :=
    (mul_le_mul (mul_le_mul h2r1 (le_max_left _ _) hCC₁ h2r) (le_max_left _ _) hG₁
      (mul_nonneg h2r (le_max_of_le_left hCC₁))).trans hrsc
  have hCwcγ₂ : 2 ^ 5 * r ^ 27 * G₂ ≤ Cw * cγ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h2r).trans hCwcγ
  have hL2 : (2 : ℝ) * L ≤ sc := by exact_mod_cast (by omega : 2 * L ≤ sc)
  have hqθ₁ : 2 * |e| * (3 * L * θ₁) ≤ 1 := by
    rw [abs_of_pos he]
    have : e * θ₁ * (2 * L) ≤ e * θ₁ * sc :=
      mul_le_mul_of_nonneg_left hL2 (mul_nonneg he.le hθ₁0)
    linarith
  have hκ' : decay₀ ≤ κ - decay₀ - 1 := by have := decay₀_nonneg; linarith
  have hwl' : wl = fun j ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 := funext hwl
  have hFb : ∀ ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M R θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)), ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := fun ζ hζ Y hY z ↦ by
    rw [hwl']
    exact H₂ Γ hΓ hΓΓ hanti M K' m hm sc K hNK hLK hdvd hodd hN3 hsc hL5 hLsc hw6 hρ1 r hr hrsc₂ e
      ε θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ hsmall₂ h96 h88 hcγ hCw hCwcγ₂ h112
      hκ' hR' α hα m' hm' 𝒳 h𝒳 b p₀ θP hZbox ζ hζ Y (h𝒴 Y hY) z
  exact isAnalyticOn_levelZeroFluctuationLogarithm_of_differentiableOn chamberGamma w ρ _ _ L m Γ
    bL _ e α m' 𝒳 b p₀ wl h𝒴
    ((Extraction.isOpen_splitGaugeDomain hθ).prod Extraction.isOpen_differenceDomain) hκ he hcS hFb
    (fun ζ _ Y _ z ↦ val_liftContinuous_levelZeroFiniteActivity chamberGamma w ρ _ _ L m Γ bL _ e
      α m' 𝒳 b p₀ wl ζ Y z)
    (fun Y _ z S ↦ H₁ Γ hΓ hΓΓ hanti (M * K') m hm sc K hNK hdvd hodd hN3 hsc hMc₁ e e ε θ R θ₀ θ₁
      M he hr₁ hθ (NeZero.pos M) hR hθ₀n hθ₁n hqθ₁ hsmall₁ α _ m' _ 𝒳 Y S) hΛ

/-- **The norm clause of [NL1, prop:rgnl-scaled-correction] at `k = 0` without the premise `hFb`**
(QED3.tex 31a47c5 l.12526–12530 at `k = 0`; alongside `activityNorm_levelZeroScaledCorrection_le`,
whose premise `hFb` at the scaled pairs is discharged here by
`exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain` and the scaled-domain
inclusion `connectionScale_add_seam_mem_splitGaugeDomain_prod` at `k = 0`; reduction, NOT the
source statement, to the photon box bound `hZbox` and the locality labels `lblk`): with the
constants of the `F`-bound, on the cubes of side `s_c = M` (`L^0 M`), `K = L K'`, the enlargement
`R = L M`, the level-`1` connection domain `dom'` (charge `L^{1/2} e`), the source's torus data
and `q = e`, the old weights `h_0/4` (`hwl`), under the conditions of the `F`-bound and of the
norm reduction (`K' ≥ 13`, `θ ≥ 0`, `e^ε ≤ 1 - L^{-7/8+ε/2}`, `κ ≥ 7κ₀ + 7`,
`L(κ - 6κ₀ - 4) - 1 ≥ κ`, `c_S e^{1/4-5ε} ≤ 1`, `c_S L³ e^ε ≤ 1`), at every fermion boundary
character `α_χ`: `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` on `dom'` at the printed level-`1` weights. The
halo `3M/2 + 3L + 2 ≤ L M` follows from `L ≥ 5`, `L² ≤ M`. -/
theorem exists_activityNorm_levelZeroScaledCorrection_le_of_photon (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m → L ∣ L ^ 0 * M →
      Odd (L ^ 0 * M / L) → 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) → 4 * L < L ^ 0 * M →
      5 ≤ L → L ^ 2 ≤ L ^ 0 * M → 13 ≤ K' → w (Fin.last 3) = 6 → ρ ≤ 1 →
      ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ ((L ^ 0 * M : ℕ) : ℝ) →
      ∀ (e ε θ θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
      1 < contourRadius₁ e ε → 0 ≤ θ → e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) →
      e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      e * (3 * ((L ^ 0 * M : ℕ) : ℝ) * θ₁) ≤ 1 →
      CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      96 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 →
      88 * ((L ^ 0 * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
      1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
      112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → 7 * decay₀ + 7 ≤ κ →
      Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
      κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
      10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1 →
      ∀ α : ℝ, 0 ≤ α → ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ),
      ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
      ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
      (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {κb : Type*} [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
        (p₀ : ℝ) [Fact (0 < p₀)]
        (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
        [Fact (∀ j, 0 < wl j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
          (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
      ∀ θP : ℝ,
      (∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
        (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ,
          (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ 0) Set.univ θP (e ^ (-ε / 2) / 2)
            (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
              (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b z σ')) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
        ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Fin 3 → ZMod (L * K')),
      (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ) →
      ∀ {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))},
      dom' = connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
      activityNorm (fun j : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
        (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ m'
          𝒳 b p₀ wl 𝒴 Λ 𝒳') ≤
        ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain w ρ hρ hw0 L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ m hm hdvd hodd hN3 hsc hL5 hLsc
    hK' hw6 hρ1 r hr hrsc e ε θ θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hθ hc hθ₀n hθ₁n hqθ hsmall h96
    h88 hcγ hCw hCwcγ h112 hκ hR' hcS hLκ hcSL α hα αχ m' hm' _ _ _ 𝒳 h𝒳 κb _ b p₀ _ wl _ _ hwl
    θP hZbox 𝒴 h𝒴 Λ hΛ 𝒳' h𝒳' lblk hlblk dom' hdom' ↦ ?_⟩
  have hR : 3 * ((L ^ 0 * M : ℕ) : ℝ) / 2 + 3 * L + 2 ≤ (L : ℝ) * M := by
    have hLM : (L : ℝ) ^ 2 ≤ M := by
      have : L ^ 2 ≤ M := by simpa using hLsc
      exact_mod_cast this
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    simp only [pow_zero, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hLM (by linarith : (0 : ℝ) ≤ L - 3 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (sq_nonneg (L : ℝ))]
  have hκ' : decay₀ ≤ κ - decay₀ - 1 := by have := decay₀_nonneg; linarith
  have hwl' : wl = fun j ↦
      activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1 := funext hwl
  have hFb : ∀ ζ ∈ dom', ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m'
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 b fun c ↦ (z c : ℝ)) 𝒳
          ((connectionScale L (L ^ 0) (M * K') ζ).1 +
            (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
              (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (connectionScale L (L ^ 0) (M * K') ζ).2)
          Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y) := fun ζ hζ Y hY z ↦ by
    rw [hwl']
    exact H Γ hΓ hΓΓ hanti M K' m hm (L ^ 0 * M) (L * K') (by ring) rfl hdvd hodd hN3 hsc hL5 hLsc
      hw6 hρ1 r hr hrsc e ε θ ((L : ℝ) * M) θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ
      hsmall h96 h88 hcγ hCw hCwcγ h112 hκ' hR' α hα m' hm' 𝒳 h𝒳 b p₀ θP hZbox _
      (connectionScale_add_seam_mem_splitGaugeDomain_prod (k := 0) (by omega) hK' he
        (by linarith) hθ hc αχ (hdom' ▸ hζ)) Y (h𝒴 Y hY) z
  exact activityNorm_levelZeroScaledCorrection_le chamberGamma w ρ _ _ L m Γ bL _ e α αχ m' 𝒳 b
    p₀ wl h𝒴 hΛ h𝒳' hL (by omega) lblk hlblk hκ he hα (by linarith) hwl hcS hLκ hcSL hFb

end LevelZeroActivityBoundConsumers

section LevelZeroPhotonConstants

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix

/-- **The first contour radius exceeds one** under the printed `88 M³ e^{1/4-6ε} ≤ 1`
(QED3.tex 31a47c5 l.11258; `contourRadii_le`: `r₁ ≥ r₄ ≥ 88`, prop:rgnl-contour-domains). -/
theorem one_lt_contourRadius₁_of_small {e ε M : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) :
    1 < contourRadius₁ e ε := by
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  linarith

/-- **The level-zero charge distance is nonnegative**: `e(3L(θ₀ + 2θ₁)) ≥ 0` for `e > 0` and the
reference distances `θ₀ ≥ e^{-3/4+ε}`, `θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`. -/
theorem levelZero_chargeDistance_nonneg {e ε θ₀ θ₁ L : ℝ} (hL : 0 ≤ L) (he : 0 < e)
    (hθ₀ : e ^ (-3 / 4 + ε) ≤ θ₀)
    (hθ₁ : e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁) :
    0 ≤ e * (3 * L * (θ₀ + 2 * θ₁)) := by
  have h1 := Real.rpow_pos_of_pos he (-3 / 4 + ε)
  have h2 := Real.rpow_pos_of_pos he (-1 + 2 * ε)
  have h3 := Real.rpow_pos_of_pos he (-3 / 4 + 4 * ε)
  have h : 0 ≤ θ₀ + 2 * θ₁ := by linarith
  exact mul_nonneg he.le (mul_nonneg (mul_nonneg (by norm_num) hL) h)

/-- **The level-zero constant conditions pass to smaller constants**: `2⁵ r²⁷ C_C G₀ ≤ s_c`,
`C_V x G₀ ≤ 1/2` and `2⁵ r²⁷ G₀ ≤ C_w c_γ` at `(G₀', C_V', C_C')` give them at every
`0 ≤ G₀ ≤ G₀'`, `0 ≤ C_V ≤ C_V'`, `0 ≤ C_C ≤ C_C'` (`r ≥ 1`, `x ≥ 0`). -/
theorem levelZero_constantConditions_of_le {G G' CV CV' CC CC' r x sc Cw cγ : ℝ} (hG : 0 ≤ G)
    (hCV : 0 ≤ CV) (hCC : 0 ≤ CC) (hGG : G ≤ G') (hCVV : CV ≤ CV') (hCCC : CC ≤ CC')
    (hr : 1 ≤ r) (hx : 0 ≤ x) (h₁ : 2 ^ 5 * r ^ 27 * CC' * G' ≤ sc)
    (h₂ : CV' * x * G' ≤ 1 / 2) (h₃ : 2 ^ 5 * r ^ 27 * G' ≤ Cw * cγ) :
    2 ^ 5 * r ^ 27 * CC * G ≤ sc ∧ CV * x * G ≤ 1 / 2 ∧ 2 ^ 5 * r ^ 27 * G ≤ Cw * cγ := by
  have h2r : (0 : ℝ) ≤ 2 ^ 5 * r ^ 27 :=
    mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hr) 27)
  refine ⟨le_trans ?_ h₁, le_trans ?_ h₂, le_trans (mul_le_mul_of_nonneg_left hGG h2r) h₃⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hCCC h2r) hGG hG (mul_nonneg h2r (hCC.trans hCCC))
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hCVV hx) hGG hG (mul_nonneg (hCV.trans hCVV) hx)

/-- **eq:rgnl-F-bound, the holomorphy of `E_0^#` and the norm of `E_0^*` at `k = 0` at the photon
constants** (QED3.tex 31a47c5: prop:rgnl-finite-bounds l.11822–11824 at the data of
prop:rgnl-finite-locality l.11580–11590; prop:rgnl-scaled-correction l.12526–12530 and the
holomorphy of `E_k^#`, l.12579, at `k = 0`): after the odd side `L`, the chamber data, the
Hölder exponent `0 ≤ θ < 1` and the basis `b` of the block axial kernel, there are the
level-zero fermion constants `G₀, C_V, C_C` (the larger of those of
`exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain`,
`exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain_of_photon` and
`exists_activityNorm_levelZeroScaledCorrection_le_of_photon`) and the photon constants
`C_P ≥ 4e²`, `0 < γ_P ≤ 1` of `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`
(thm:maxwell-block, MBM1 prop:photon-domain-preservation, QED3.tex l.6228–6289) such that the
three clauses of those theorems hold with their premise `hZbox` (the photon box bound
`|Z(s')|_* ≤ ½e^{-ε/2}` of prop:rgnl-contour-domains, l.11297–11300) replaced by the printed
photon conditions at level zero (`n = L^0`, `N = M K'`, `K = L K'`, `M' = M`):
(photon-weakening-scale) `2·402 log r ≤ γ_P M` (l.6071), `C_w ≥ 116 C_P r^{402}`,
`0 < γ_w ≤ γ_P/2`, `c_γ` bounding the bond and basis row sums at `γ_w` (l.6228–6236), and
(photon-domain-small-charge) `p₀ ≤ e^{-ε/4}`, `2 C_w² c_γ² (3 L^{9/2}) e^{ε/4} ≤ 1`
(l.6241–6247), and their premise `r₁ > 1` derived from `88 M³ e^{1/4-6ε} ≤ 1`
(`one_lt_contourRadius₁_of_small`). No premise is the conclusion of another statement; the
constants `G₀, C_V, C_C` are the carrier's existential constants, not yet identified with the
printed `a'` (Divergences DEF-CHAMBER-HK-PHASE). The three clauses: (a) `F(z, Y)` at the photon
field `Z(s'; z)` has `‖F(z, Y)‖_{(h_0/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ-2κ₀-2) d_M(Y)}` at
every `ζ ∈ R̃_0^- × 𝔛_0` and box point `z`; (b) every coefficient of `E_0^#(X; ζ)` is
holomorphic on `R̃_0^- × 𝔛_0`; (c) `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` on the level-`1` connection
domain. -/
theorem exists_photonConstants_levelZeroFiniteBounds (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧ ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧
      γP ≤ 1 ∧
      (∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ (0 : ℕ) * (L * (M * K')) → L * K' = K → L ∣ sc →
        Odd (sc / L) → 3 * sc + L ≤ L ^ (0 : ℕ) * (L * (M * K')) → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
        w (Fin.last 3) = 6 → ρ ≤ 1 →
        ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
        ∀ (e ε R θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
        3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
        e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
        e * (3 * sc * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
        96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 → 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
        1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
        112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → decay₀ ≤ κ - decay₀ - 1 →
        Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
        ∀ α : ℝ, 0 ≤ α → ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ (0 : ℕ) * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ (0 : ℕ) * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
        (∀ X ∈ 𝒳, X.Nonempty ∧
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected) →
        ∀ (p₀ γw : ℝ), 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) → 0 < γw → γw ≤ γP / 2 →
        (∀ x : Fin 3 → ZMod (L * (M * K')),
          ∑ j : LatticeLink (Fin 3 → ZMod (L * (M * K'))) (Fin 3),
            Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) →
        (∀ Υ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          ∑ Υ' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
            Real.exp (-γw * ZMod.setTorusSupDist (sliceBasisSites L (M * K') Υ)
              (sliceBasisSites L (M * K') Υ')) ≤ cγ) →
        2 * 402 * Real.log r ≤ γP * M → 116 * CP * r ^ 402 ≤ Cw →
        2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 →
        ∀ ζ ∈ splitGaugeDomain (L ^ (0 : ℕ)) (L * (M * K')) M R θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ (0 : ℕ)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
        ∀ Y : Finset (Fin 3 → ZMod K),
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected →
        ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          Set.Icc (-p₀) p₀),
          weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ (0 : ℕ) * (L * (M * K'))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ (0 : ℕ) * (L * (M *
                K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48)
              (fun j ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
              (ofLex g))
            (levelZeroFiniteActivity chamberGamma w ρ
              (ZMod.torusCast (L ^ (0 : ℕ) * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ (0 : ℕ)) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ (0 : ℕ) * (L * (M * K')))) L 1 ZMod.torusLift)
              e α L m'
              (weakenedBasisFluctuation (L ^ (0 : ℕ)) L M K M K' 0 b fun c ↦ (z c : ℝ)) 𝒳 ζ Y) ≤
            36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
              Real.exp (-(κ - 2 * decay₀ - 2) * size K Y)) ∧
      (∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ (0 : ℕ) * (L * (M * K')) → L * K' = K → L ∣ sc →
        Odd (sc / L) → 3 * sc + L ≤ L ^ (0 : ℕ) * (L * (M * K')) → 4 * L < sc → 5 ≤ L → L ^ 2 ≤ sc →
        w (Fin.last 3) = 6 → ρ ≤ 1 →
        ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ sc →
        ∀ (e ε R θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
        3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
        e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
        e * (3 * sc * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
        96 * (sc : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 → 88 * (sc : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
        1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
        112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → 7 * decay₀ + 7 ≤ κ →
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
        Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
        ∀ α : ℝ, 0 ≤ α → ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ (0 : ℕ) * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ (0 : ℕ) * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod K))),
        (∀ X ∈ 𝒳, X.Nonempty ∧
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected) →
        ∀ (p₀ : ℝ) [Fact (0 < p₀)]
          (wl : ActivityLeg (L ^ (0 : ℕ) * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g :
              ((ChamberSite (L ^ (0 : ℕ) * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ γw : ℝ, p₀ ≤ e ^ (-ε / 4) → 0 < γw → γw ≤ γP / 2 →
        (∀ x : Fin 3 → ZMod (L * (M * K')),
          ∑ j : LatticeLink (Fin 3 → ZMod (L * (M * K'))) (Fin 3),
            Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) →
        (∀ Υ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          ∑ Υ' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
            Real.exp (-γw * ZMod.setTorusSupDist (sliceBasisSites L (M * K') Υ)
              (sliceBasisSites L (M * K') Υ')) ≤ cγ) →
        2 * 402 * Real.log r ≤ γP * M → 116 * CP * r ^ 402 ≤ Cw →
        2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod K))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod K))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod K)).induce (Y : Set (Fin 3 → ZMod K))).Connected) →
        IsAnalyticOn (splitGaugeDomain (L ^ (0 : ℕ)) (L * (M * K')) M R θ
            ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
            ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
            differenceDomain (L ^ (0 : ℕ)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦
          levelZeroFluctuationLogarithm chamberGamma w ρ
            (ZMod.torusCast (L ^ (0 : ℕ) * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ (0 : ℕ)) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ (0 : ℕ) * (L * (M * K')))) L 1 ZMod.torusLift) e α
            m' 𝒳 b p₀ wl 𝒴 Λ X ζ) ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m → L ∣ L ^ (0 : ℕ) * M →
        Odd (L ^ (0 : ℕ) * M / L) → 3 * (L ^ (0 : ℕ) * M) + L ≤ L ^ (0 : ℕ) * (L * (M * K')) →
        4 * L < L ^ (0 : ℕ) * M →
        5 ≤ L → L ^ 2 ≤ L ^ (0 : ℕ) * M → 13 ≤ K' → w (Fin.last 3) = 6 → ρ ≤ 1 →
        ∀ r : ℝ, 1 ≤ r → (2 : ℝ) ^ 5 * r ^ 27 * CC * G₀ ≤ ((L ^ (0 : ℕ) * M : ℕ) : ℝ) →
        ∀ (e ε θ₀ θ₁ κ Cw cγ : ℝ), 0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 200 →
        e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) → e ^ (-3 / 4 + ε) ≤ θ₀ →
        e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
        e * (3 * ((L ^ (0 : ℕ) * M : ℕ) : ℝ) * θ₁) ≤ 1 →
        CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
        96 * ((L ^ (0 : ℕ) * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 →
        88 * ((L ^ (0 : ℕ) * M : ℕ) : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 →
        1 ≤ cγ → r ^ 8 ≤ Cw → 2 ^ 5 * r ^ 27 * G₀ ≤ Cw * cγ →
        112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 → 7 * decay₀ + 7 ≤ κ →
        Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ r - 1 →
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 →
        κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1 →
        ∀ α : ℝ, 0 ≤ α → ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m' : ℂ),
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ (0 : ℕ) * (L * (M * K'))) (L ^ (0 : ℕ) * M)
            (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ (0 : ℕ) * (M * K')) (L * L ^ (0 : ℕ) * M)
            (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ (0 : ℕ) * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
        (∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (p₀ : ℝ) [Fact (0 < p₀)]
          (wl : ActivityLeg (L ^ (0 : ℕ) * (L * (M * K'))) (L ^ (0 : ℕ) * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g :
              ((ChamberSite (L ^ (0 : ℕ) * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∀ γw : ℝ, p₀ ≤ e ^ (-ε / 4) → 0 < γw → γw ≤ γP / 2 →
        (∀ x : Fin 3 → ZMod (L * (M * K')),
          ∑ j : LatticeLink (Fin 3 → ZMod (L * (M * K'))) (Fin 3),
            Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) →
        (∀ Υ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
          ∑ Υ' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
            Real.exp (-γw * ZMod.setTorusSupDist (sliceBasisSites L (M * K') Υ)
              (sliceBasisSites L (M * K') Υ')) ≤ cγ) →
        2 * 402 * Real.log r ≤ γP * M → 116 * CP * r ^ 402 ≤ Cw →
        2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 →
        ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}, (∀ Y, Y ∈ Λ ↔
          ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
            (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
          Fin 3 → ZMod (L * K')),
        (∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ) →
        ∀ {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ (0 : ℕ) * (M * K'))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L * L ^ (0 : ℕ) * (M * K'))) (Fin 3) → ℂ))},
        dom' = connectionDomain (ι := Fin 3) (L * L ^ (0 : ℕ)) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) →
        activityNorm (fun j : ActivityLeg (L * L ^ (0 : ℕ) * (M * K')) (L * L ^ (0 : ℕ) * M)
            (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size K') dom'
          (levelZeroScaledCorrection chamberGamma w ρ
            (ZMod.torusCast (L ^ (0 : ℕ) * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ (0 : ℕ)) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ (0 : ℕ) * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨Ga, hGa, CVa, hCVa, CCa, hCCa, Ha⟩ :=
    exists_weightedCoeffNorm_levelZeroFiniteActivity_le_splitGaugeDomain w ρ hρ hw0 L hL hbL
  obtain ⟨Gb, hGb, CVb, hCVb, CCb, hCCb, Hb⟩ :=
    exists_isAnalyticOn_levelZeroFluctuationLogarithm_splitGaugeDomain_of_photon w ρ hρ hw0 L hL
      hbL
  obtain ⟨Gc, hGc, CVc, hCVc, CCc, hCCc, Hc⟩ :=
    exists_activityNorm_levelZeroScaledCorrection_le_of_photon w ρ hρ hw0 L hL hbL
  obtain ⟨CP, γP, hCP, hγP, hγP1, -, -, -, -, hP⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hθ0 hθ1 L hL b
  have hGa' : Ga ≤ max Ga (max Gb Gc) := le_max_left _ _
  have hGb' : Gb ≤ max Ga (max Gb Gc) := (le_max_left _ _).trans (le_max_right _ _)
  have hGc' : Gc ≤ max Ga (max Gb Gc) := (le_max_right _ _).trans (le_max_right _ _)
  have hVa' : CVa ≤ max CVa (max CVb CVc) := le_max_left _ _
  have hVb' : CVb ≤ max CVa (max CVb CVc) := (le_max_left _ _).trans (le_max_right _ _)
  have hVc' : CVc ≤ max CVa (max CVb CVc) := (le_max_right _ _).trans (le_max_right _ _)
  have hCa' : CCa ≤ max CCa (max CCb CCc) := le_max_left _ _
  have hCb' : CCb ≤ max CCa (max CCb CCc) := (le_max_left _ _).trans (le_max_right _ _)
  have hCc' : CCc ≤ max CCa (max CCb CCc) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max Ga (max Gb Gc), hGa.trans hGa', max CVa (max CVb CVc), hCVa.trans hVa',
    max CCa (max CCb CCc), hCCa.trans hCa', CP, γP, hCP, hγP, hγP1, ?_, ?_, ?_⟩
  · intro Γ hΓ hΓΓ hanti M K' _ _ m hm sc K _ hNK hLK hdvd hodd hN3 hsc hL5 hLsc hw6 hρ1 r hr hrsc
      e ε R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hR hθ₀n hθ₁n hqθ hsmall h96 h88 hcγ hCw hCwcγ h112 hκ hR'
      α hα m' hm' _ _ 𝒳 h𝒳 p₀ γw hp₀0 hp₀ hγw hγwP hrow hbas hlog hCwP hph ζ hζ Y hY z
    have hscM : sc = M :=
      Nat.eq_of_mul_eq_mul_right (NeZero.pos K) (by rw [hNK, ← hLK]; ring)
    have hM9 : 9 ≤ M := by
      rw [← hscM]; exact le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hL5 2)) hLsc
    have hK2 : 2 ≤ K := by
      rw [← hLK]; exact le_trans (by omega) (Nat.le_mul_of_pos_right L (NeZero.pos K'))
    have hMK : M * K = L * (M * K') := by rw [← hLK]; ring
    have hc := levelZero_constantConditions_of_le hGa hCVa hCCa hGa' hVa' hCa' hr
      (levelZero_chargeDistance_nonneg (Nat.cast_nonneg L) he hθ₀n hθ₁n) hrsc hsmall hCwcγ
    have hr₁ := one_lt_contourRadius₁_of_small he he1 hε0 hε'
      (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt hsc)) h88
    have hZbox := hP (L ^ 0) (M * K') M K M K' 0 hL.pow hMK hM9 hK2 rfl hM9 r hr hlog hlog hCwP hγw
      hγwP hrow hbas he hp₀0 hp₀ hph
    exact Ha Γ hΓ hΓΓ hanti M K' m hm sc K hNK hLK hdvd hodd hN3 hsc hL5 hLsc hw6 hρ1 r hr hc.1 e ε
      θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hR hθ₀n hθ₁n hqθ hc.2.1 h96 h88 hcγ hCw hc.2.2 h112 hκ
      hR' α hα m' hm' 𝒳 h𝒳 b p₀ θ hZbox ζ hζ Y hY z
  · intro Γ hΓ hΓΓ hanti M K' _ _ m hm sc K _ hNK hLK hdvd hodd hN3 hsc hL5 hLsc hw6 hρ1 r hr hrsc
      e ε R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hR hθ₀n hθ₁n hqθ hsmall h96 h88 hcγ hCw hCwcγ h112 hκ hcS
      hR' α hα m' hm' _ _ 𝒳 h𝒳 p₀ _ wl _ _ hwl γw hp₀ hγw hγwP hrow hbas hlog hCwP hph 𝒴 h𝒴 Λ hΛ
    have hscM : sc = M :=
      Nat.eq_of_mul_eq_mul_right (NeZero.pos K) (by rw [hNK, ← hLK]; ring)
    have hM9 : 9 ≤ M := by
      rw [← hscM]; exact le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hL5 2)) hLsc
    have hK2 : 2 ≤ K := by
      rw [← hLK]; exact le_trans (by omega) (Nat.le_mul_of_pos_right L (NeZero.pos K'))
    have hMK : M * K = L * (M * K') := by rw [← hLK]; ring
    have hc := levelZero_constantConditions_of_le hGb hCVb hCCb hGb' hVb' hCb' hr
      (levelZero_chargeDistance_nonneg (Nat.cast_nonneg L) he hθ₀n hθ₁n) hrsc hsmall hCwcγ
    have hr₁ := one_lt_contourRadius₁_of_small he he1 hε0 hε'
      (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt hsc)) h88
    have hZbox := hP (L ^ 0) (M * K') M K M K' 0 hL.pow hMK hM9 hK2 rfl hM9 r hr hlog hlog hCwP hγw
      hγwP hrow hbas he (Fact.out : 0 < p₀).le hp₀ hph
    exact Hb Γ hΓ hΓΓ hanti M K' m hm sc K hNK hLK hdvd hodd hN3 hsc hL5 hLsc hw6 hρ1 r hr hc.1 e ε
      θ R θ₀ θ₁ κ Cw cγ he he1 hε0 hε' hr₁ hθ0 hR hθ₀n hθ₁n hqθ hc.2.1 h96 h88 hcγ hCw hc.2.2 h112
      hκ hcS hR' α hα m' hm' 𝒳 h𝒳 b p₀ wl hwl θ hZbox h𝒴 hΛ
  · intro Γ hΓ hΓΓ hanti M K' _ _ m hm hdvd hodd hN3 hsc hL5 hLsc hK' hw6 hρ1 r hr hrsc e ε θ₀ θ₁ κ
      Cw cγ he he1 hε0 hε' hcL hθ₀n hθ₁n hqθ hsmall h96 h88 hcγ hCw hCwcγ h112 hκ hR' hcS hLκ hcSL
      α hα αχ m' hm' _ _ _ 𝒳 h𝒳 p₀ _ wl _ _ hwl γw hp₀ hγw hγwP hrow hbas hlog hCwP hph 𝒴 h𝒴 Λ hΛ
      𝒳' h𝒳' lblk hlblk dom' hdom'
    have hLM : L ^ 2 ≤ M := by simpa using hLsc
    have hM9 : 9 ≤ M := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_left hL5 2)) hLM
    have hK2 : 2 ≤ L * K' := le_trans (by omega) (Nat.le_mul_of_pos_right L (NeZero.pos K'))
    have hMK : M * (L * K') = L * (M * K') := by ring
    have hc := levelZero_constantConditions_of_le hGc hCVc hCCc hGc' hVc' hCc' hr
      (levelZero_chargeDistance_nonneg (Nat.cast_nonneg L) he hθ₀n hθ₁n) hrsc hsmall hCwcγ
    have hr₁ := one_lt_contourRadius₁_of_small he he1 hε0 hε'
      (Nat.one_le_cast.2 ((Nat.zero_le _).trans_lt hsc)) h88
    have hZbox := hP (L ^ 0) (M * K') M (L * K') M K' 0 hL.pow hMK hM9 hK2 rfl hM9 r hr hlog hlog
      hCwP hγw hγwP hrow hbas he (Fact.out : 0 < p₀).le hp₀ hph
    exact Hc Γ hΓ hΓΓ hanti M K' m hm hdvd hodd hN3 hsc hL5 hLsc hK' hw6 hρ1 r hr hc.1 e ε θ θ₀ θ₁ κ
      Cw cγ he he1 hε0 hε' hr₁ hθ0 hcL hθ₀n hθ₁n hqθ hc.2.1 h96 h88 hcγ hCw hc.2.2 h112 hκ hR' hcS
      hLκ hcSL α hα αχ m' hm' 𝒳 h𝒳 b p₀ wl hwl θ hZbox h𝒴 hΛ h𝒳' lblk hlblk hdom'

end LevelZeroPhotonConstants

section LevelZeroChargeCeiling

open Filter Topology LatticeGauge.Abelian

/-- **The printed box radius below the charge ceiling**: for every exponent `p` and `ε > 0` the
radius `p_{0,0} = (-log e)^p` of eq:photon-domain-small-charge (QED3.tex 31a47c5 l.6237–6243 at
`k = 0`, `e_0 = e`) satisfies `0 < p_{0,0} ≤ e^{-ε/4}` for every small charge `e > 0`. -/
theorem eventually_neg_log_rpow_le {p ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < (-Real.log e) ^ p ∧ (-Real.log e) ^ p ≤ e ^ (-ε / 4) := by
  have ht : Tendsto (fun e : ℝ ↦ -Real.log e) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hb := (isLittleO_rpow_exp_pos_mul_atTop p (by positivity : 0 < ε / 4)).bound one_pos
  filter_upwards [ht.eventually hb, ht.eventually (eventually_gt_atTop 0),
    eventually_mem_nhdsWithin] with e h1 h2 he
  have he0 : (0 : ℝ) < e := he
  have hp := Real.rpow_pos_of_pos h2 p
  refine ⟨hp, ?_⟩
  have hexp : e ^ (-ε / 4) = Real.exp (ε / 4 * -Real.log e) := by
    rw [Real.rpow_def_of_pos he0]; congr 1; ring
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at h1
  rw [hexp]
  exact h1

/-- **One charge ceiling for the level-zero finite bounds**: the hypotheses of the three clauses
of `exists_photonConstants_levelZeroFiniteBounds` hold together, with the constants chosen in the
order of prop:ordered-constants (QED3.tex 31a47c5 l.20871–20918) and of the fixed parameters and
charge range of §RGNL (l.11236–11268). First the polymer rate `κ ≥ 7κ₀ + 7` (here
`κ = 9κ₀ + 7`, so `κ₀ ≤ κ - κ₀ - 1`); then EVERY odd side `L ≥ 5` has `L(κ - 6κ₀ - 4) - 1 ≥ κ`
(eq:constants-L); after `L`, for all fermion and photon constants `G₀, C_V, C_C ≥ 0`, `C_P`,
`γ_P > 0` (no dependence on `M`) and every rate `0 < γ_w ≤ γ_P/2` there is `c_γ ≥ 1` bounding
the bond and basis row sums at `γ_w` on every torus (l.6228–6236, `exists_summabilityConstant`)
with `c_γ ≥ 8 G₀`; then every sufficiently large power `M` of `L` (`s_c = M`) has `L ∣ M`,
`M / L` odd, `M > 4L`, `M ≥ L²`, `3M + L ≤ L M`, the halo `3M/2 + 3L + 2 ≤ L M` (enlargement
`R = L M`), and at `r = M^{α₀}`, `α₀ = 1/54`: `r ≥ 1`, `2⁵ r²⁷ C_C G₀ ≤ M` (the carrier's form of
`M ≥ M_F`), `804 α₀ log M ≤ γ_P M`, `M^{α₀} - 1 ≥ e^{κ̂}` (eq:constants-M, l.20913–20918); then
for every `C^F` the printed weight `C_w = 64 K_pol max{C^F, 116 C_P M^{402α₀}, 4e^{2γ_w}M^{27α₀}}`
(`topConst`, eq:rgcov-top-constants l.12900–12905) has `C_w ≥ 1`, `C_w ≥ r⁸`,
`C_w c_γ ≥ 2⁵ r²⁷ G₀` and `C_w ≥ 116 C_P r^{402}`; then for every `0 < ε ≤ 1/200` and cutoff
exponent `p` there is a charge ceiling `ē > 0` such that every charge `0 < e ≤ ē` has `e < 1`,
`e^ε ≤ 1 - L^{-7/8+ε/2}`, at the reference distances `θ₀ = e^{-3/4+ε}`,
`θ₁ = e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4` the FBM1 conditions `e (3 M θ₁) ≤ 1` and
`C_V e (3L(θ₀ + 2θ₁)) G₀ ≤ 1/2`, the printed `96 M³ e^{1/4} ≤ 1`, `88 M³ e^{1/4-6ε} ≤ 1`,
`112 C_w² c_γ e^{2ε} ≤ 3`, `c_S e^{1/4-5ε} ≤ 1`, `c_S L³ e^ε ≤ 1` (eq:rgnl-fixed-smallness,
l.11248–11263), and, at the printed box radius `p_{0,0} = (-log e)^p > 0`, `p_{0,0} ≤ e^{-ε/4}`
and `2 C_w² c_γ² (3 L^{9/2}) e^{ε/4} ≤ 1` (eq:photon-domain-small-charge, l.6241–6247). -/
theorem exists_chargeCeiling_levelZeroFiniteBounds_conditions :
    ∃ κ : ℝ, 7 * decay₀ + 7 ≤ κ ∧ decay₀ ≤ κ - decay₀ - 1 ∧
    ∀ (L : ℕ) [NeZero L], Odd L → 5 ≤ L → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 ∧
    ∀ (κb : Type*) [Fintype κb] (G₀ CV CC CP γP : ℝ), 0 ≤ G₀ → 0 ≤ CV → 0 ≤ CC → 0 < γP →
    ∀ γw : ℝ, 0 < γw → γw ≤ γP / 2 → ∃ cγ : ℝ, 1 ≤ cγ ∧ 8 * G₀ ≤ cγ ∧
      (∀ (N : ℕ) [NeZero N],
        (∀ x : Fin 3 → ZMod (L * N), ∑ j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3),
          Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) ∧
        ∀ Υ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N,
          ∑ Υ' : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N,
            Real.exp (-γw * ZMod.setTorusSupDist (sliceBasisSites L N Υ)
              (sliceBasisSites L N Υ')) ≤ cγ) ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ L ^ 2 ≤ M ∧
        3 * M + L ≤ L * M ∧ 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M ∧
        1 ≤ (M : ℝ) ^ (1 / 54 : ℝ) ∧ 2 ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * CC * G₀ ≤ M ∧
        2 * 402 * Real.log ((M : ℝ) ^ (1 / 54 : ℝ)) ≤ γP * M ∧
        Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ (M : ℝ) ^ (1 / 54 : ℝ) - 1 ∧
        ∀ CF Cw : ℝ, Cw = topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) γw M →
        1 ≤ Cw ∧ ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 8 ≤ Cw ∧
        2 ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * G₀ ≤ Cw * cγ ∧
        116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402 ≤ Cw ∧
        ∀ ε p : ℝ, 0 < ε → ε ≤ 1 / 200 → ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
          e < 1 ∧ e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) ∧
          e * (3 * M * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)) ≤ 1 ∧
          CV * (e * (3 * L * (e ^ (-3 / 4 + ε) + 2 * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) +
            e ^ (-3 / 4 + 4 * ε) / 4)))) * G₀ ≤ 1 / 2 ∧
          96 * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤ 1 ∧ 88 * (M : ℝ) ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 ∧
          112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 ∧
          10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
          10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3 * e ^ ε ≤ 1 ∧
          0 < (-Real.log e) ^ p ∧ (-Real.log e) ^ p ≤ e ^ (-ε / 4) ∧
          2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 := by
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 9 * decay₀ + 7 := ⟨_, rfl⟩
  refine ⟨κ, by rw [hκdef]; linarith, by rw [hκdef]; linarith, fun L _ hL hL5 ↦ ⟨?_,
    fun κb _ G₀ CV CC CP γP hG₀ hCV hCC hγP γw hγw hγwP ↦ ?_⟩⟩
  · have hL3' : (3 : ℝ) ≤ L := by exact_mod_cast (by omega : 3 ≤ L)
    rw [hκdef]
    nlinarith [mul_nonneg (sub_nonneg.2 hL3') (by linarith : (0 : ℝ) ≤ 3 * decay₀ + 3)]
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  obtain ⟨cγ₀, hcγ₀1, hcγ₀⟩ := exists_summabilityConstant L κb hγw one_pos
  have hcγ8 : 8 * G₀ ≤ max cγ₀ (8 * G₀) := le_max_right _ _
  refine ⟨max cγ₀ (8 * G₀), le_max_of_le_left hcγ₀1, hcγ8,
    fun N _ ↦ ⟨fun x ↦ ((hcγ₀ N).1 x).trans (le_max_left _ _),
      fun Υ ↦ ((hcγ₀ N).2.1 Υ).trans (le_max_left _ _)⟩, ?_⟩
  have hLt : Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hL1)
  have hlog : ∀ᶠ x : ℝ in atTop, 804 * (1 / 54 : ℝ) * Real.log x ≤ γP * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound
      (show 0 < γP / (804 * (1 / 54)) by positivity), eventually_ge_atTop 0] with x hx hx0
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
    calc 804 * (1 / 54 : ℝ) * Real.log x ≤ 804 * (1 / 54) * (γP / (804 * (1 / 54)) * x) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (by norm_num)
      _ = γP * x := by field_simp
  have hexp : ∀ᶠ x : ℝ in atTop, Real.exp ((2 * L + 1) ^ 3 * κ +
      Real.log (6 * sizeConst)) ≤ x ^ (1 / 54 : ℝ) - 1 :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 54)).eventually_ge_atTop
      (Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) + 1)).mono
      fun x hx ↦ by linarith
  refine Filter.eventually_map.2 ?_
  filter_upwards [eventually_ge_atTop 3,
    hLt.eventually (eventually_ge_atTop ((2 ^ 5 * CC * G₀) ^ 2)),
    hLt.eventually hlog, hLt.eventually hexp] with j hj h1 h2 h3
  have hL2 : L ^ 2 ≤ L ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have h4L : 4 * L < L ^ j := by
    have h9 : 9 ≤ L * L := Nat.mul_le_mul (by omega : 3 ≤ L) (by omega : 3 ≤ L)
    calc 4 * L < 9 * L := by omega
      _ ≤ L * L * L := Nat.mul_le_mul_right L h9
      _ = L ^ 3 := by ring
      _ ≤ L ^ j := Nat.pow_le_pow_right (by omega) hj
  have hdvd : L ∣ L ^ j := dvd_pow_self L (by omega)
  have hodd : Odd (L ^ j / L) := by
    have h := Nat.pow_div (show 1 ≤ j by omega) (NeZero.pos L)
    rw [pow_one] at h
    rw [h]
    exact hL.pow
  have hLM : L ≤ L ^ j := le_trans (Nat.le_self_pow two_ne_zero L) hL2
  try beta_reduce
  generalize L ^ j = M at hL2 h4L hdvd hodd hLM h1 h2 h3 ⊢
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (by omega)
  have hM0 : (0 : ℝ) < M := zero_lt_one.trans_le hM1
  have hLMr : (L : ℝ) ^ 2 ≤ M := by exact_mod_cast hL2
  have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hr1 : 1 ≤ (M : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hr27 : ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 = (M : ℝ) ^ (27 / 54 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
  have hs0 : 0 ≤ ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 := pow_nonneg (zero_le_one.trans hr1) 27
  have hsq := rpow_one_div_fiftyFour_pow_sq hM0.le
  have ha0 : 0 ≤ 2 ^ 5 * CC * G₀ := mul_nonneg (mul_nonneg (by norm_num) hCC) hG₀
  have has : 2 ^ 5 * CC * G₀ ≤ ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 := by
    have h := Real.sqrt_le_sqrt (h1.trans hsq.symm.le)
    rwa [Real.sqrt_sq ha0, Real.sqrt_sq hs0] at h
  have h5M := Nat.mul_le_mul_right M hL5
  refine ⟨hdvd, hodd, h4L, hL2, by omega, ?_, hr1, ?_, ?_, h3, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hLMr (by linarith : (0 : ℝ) ≤ L - 3 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (sq_nonneg (L : ℝ))]
  · calc 2 ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * CC * G₀
        = (2 ^ 5 * CC * G₀) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 := by ring
      _ ≤ ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 :=
          mul_le_mul_of_nonneg_right has hs0
      _ = M := by rw [← sq]; exact hsq
  · rw [Real.log_rpow hM0]; linarith only [h2]
  intro CF Cw hCw
  subst hCw
  have hE : 1 ≤ Real.exp (2 * γw) := Real.one_le_exp (by linarith)
  have hM27 : 0 ≤ (M : ℝ) ^ (27 / 54 : ℝ) := Real.rpow_nonneg hM0.le _
  have h4r : 4 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 ≤
      topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) γw M := by
    refine le_topConst_of_le_topConst₁ hγw.le hM1 (le_trans ?_ (four_exp_le_topConst₁ _ _ _ _))
    rw [hr27]
    nlinarith [mul_le_mul_of_nonneg_right hE hM27]
  have hr8 : ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 8 ≤ ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 :=
    pow_le_pow_right₀ hr1 (by norm_num)
  have hC1 := one_le_topConst (CF := CF) (CP := 116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) hγw.le
    hM1
  refine ⟨hC1, by linarith, ?_,
    le_topConst_of_le_topConst₁ hγw.le hM1 (le_topConst₁_right _ _ _ _), ?_⟩
  · calc 2 ^ 5 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * G₀
        = (4 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27) * (8 * G₀) := by ring
      _ ≤ _ := mul_le_mul h4r hcγ8 (by linarith) (by linarith)
  intro ε p hε hε'
  refine exists_pos_forall_le_of_eventually_nhdsGT ?_
  have h6 : 0 < 1 / 4 - 6 * ε := by linarith
  have h5 : 0 < 1 / 4 - 5 * ε := by linarith
  have hLc : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL1) (by linarith))
  filter_upwards [(eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin, eventually_mul_rpow_le 1 hLc hε,
    eventually_mul_rpow_le (9 * (M : ℝ)) one_pos hε,
    eventually_mul_rpow_le (21 * L * CV * G₀) (by norm_num : (0 : ℝ) < 1 / 2) hε,
    eventually_mul_rpow_le (96 * (M : ℝ) ^ 3) one_pos (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_rpow_le (88 * (M : ℝ) ^ 3) one_pos h6,
    eventually_mul_rpow_le (112 * (topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) γw
      M) ^ 2 * max cγ₀ (8 * G₀)) (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 2 * ε),
    eventually_mul_rpow_le (10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ)) one_pos h5,
    eventually_mul_rpow_le (10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * L ^ 3)
      one_pos hε,
    eventually_neg_log_rpow_le (p := p) hε,
    eventually_mul_rpow_le (2 * (topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) γw
      M) ^ 2 * max cγ₀ (8 * G₀) ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ))) one_pos
      (by positivity : (0 : ℝ) < ε / 4)] with e he1 he0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hcp hc9
  have he0' : (0 : ℝ) < e := he0
  obtain ⟨-, -, hθ₀, hθ₁, -, -⟩ := abs_mul_referenceDistance_le (q := e)
    (θ₀ := e ^ (-3 / 4 + ε)) (θ₁ := e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    he0' he1.le hε.le one_pos (abs_of_pos he0') (mul_one _) (mul_one _)
  rw [abs_of_pos he0', mul_one] at hθ₀ hθ₁
  have hεp := Real.rpow_pos_of_pos he0' ε
  rw [one_mul] at hc1
  refine ⟨he1, hc1, ?_, ?_, hc4, hc5, hc6, hc7, hc8, hcp.1, hcp.2, hc9⟩
  · calc e * (3 * M * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4))
        = 3 * M * (e * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)) := by
          ring
      _ ≤ 3 * M * (3 * e ^ ε) := mul_le_mul_of_nonneg_left hθ₁ (by positivity)
      _ = 9 * M * e ^ ε := by ring
      _ ≤ 1 := hc2
  · have hK : 0 ≤ 3 * L * CV * G₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL0.le) hCV) hG₀
    calc CV * (e * (3 * L * (e ^ (-3 / 4 + ε) + 2 * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) +
            e ^ (-3 / 4 + 4 * ε) / 4)))) * G₀
        = (3 * L * CV * G₀) * (e * e ^ (-3 / 4 + ε) + 2 * (e * (e ^ (-3 / 4 + ε) +
            e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4))) := by ring
      _ ≤ (3 * L * CV * G₀) * (e ^ ε + 2 * (3 * e ^ ε)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 21 * L * CV * G₀ * e ^ ε := by ring
      _ ≤ 1 / 2 := hc3

end LevelZeroChargeCeiling

end AbelianGauge
