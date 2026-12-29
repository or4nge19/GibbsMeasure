/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensityAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockStep
public import GibbsMeasure.Model.ChamberDirac.BlockPenaltyNorm
public import GibbsMeasure.Model.ChamberDirac.ComplexNorm
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest

/-!
# The terminal covariance at complex connections

TPM1 `eq:interacting-complex-covariance`: at a complex connection `z` whose fine operator
`R(z) = η⁻¹ ∑ᵢ Δᵢ(z) + μ` is within `μ / 2` of the fine operator of a `U(1)` connection `u`, with
equal blocks and complex averaging phases `‖ψ‖ ≤ c₀`, `‖ψ⁻¹‖ ≤ c₁`,

* `AffineSignedPerm.isUnit_and_l2_opNorm_inv_fineOperatorC_le`: `R(z)` is invertible with
  `‖R(z)⁻¹‖ ≤ 2 / μ` (accretivity of `R(u)`, `[M] Lemma 2.10`, and the perturbation of a matrix
  bounded below);
* `AffineSignedPerm.inv_coarseOperatorC_and_l2_opNorm_le`: wherever the fine block operator
  `F_∞(z, ψ)` is invertible, the coarse operator `D_k(B)` of the terminal density is invertible,
  `D_k(B)⁻¹ = b⁻¹ + Q R(z)⁻¹ Q♯` and `‖D_k(B)⁻¹‖ ≤ b⁻¹ + 2 c₀ c₁ / μ` (TPM1's `g₁` at
  `c₀ = c₁ = √2`);
* `AffineSignedPerm.sum_norm_inv_coarseOperatorC_apply_le`: every covariance row has sum at most
  the number of coarse components times that bound (TPM1: "each row has sum at most
  `4 ℓ_*³ g₁`");
* `AffineSignedPerm.l2_opNorm_chamberDiracC_sub_le`: the connection change of the complex chamber
  operator is bounded in `L²` by its last-bond phase changes (TPM1: "the external-hop phase
  difference gives `‖D_A - D_{A_r}‖_op ≤ 12 e_* |A₁|_∞`"), via the Schur test, and
  `AffineSignedPerm.l2_opNorm_fineOperatorC_sub_le` the same for `R(z)`.

These discharge the covariance hypotheses `hD`, `hrow` of RRM1 Propositions 6.1 and 7.1 on the
terminal density (`exists_log_terminalDensity_ratio`, `norm_log_terminalDensity_ratio_sub_le`):
`exists_log_terminalDensity_ratio_of_near_real` and
`norm_log_terminalDensity_ratio_sub_le_of_near_real` keep only the closeness of the fine operator
to that of a `U(1)` connection, the phase bounds, equal blocks and the weight conditions.

## References

* TPM1: *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), `eq:interacting-coarse-covariance`, `eq:interacting-complex-covariance`.
* RRM1: *Reference response*, proof of Proposition 6.1 (`prop:interacting-factor`): "The inverse
  exists by [TP (75)] [...] Each covariance row has sum at most `4 ℓ_*³ g₁`".
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric Set
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

/-! ### Block maps with complex phases in `L²` -/

section BlockMaps

variable {V B s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype s]
  [DecidableEq s] (β : V → B)

omit [Fintype B] in
/-- The complex average is the unimodular average after the phase diagonal. -/
theorem blockAverageUnits_eq_mul_diagonal (ψ : V → ℂˣ) :
    blockAverageUnits (s := s) β ψ =
      blockAverage β 1 * diagonal fun b : V × s ↦ (ψ b.1 : ℂ) := by
  ext a b
  rw [mul_diagonal, blockAverageUnits_apply, blockAverage_apply]
  split_ifs <;> simp [mul_comm]

omit [Fintype B] in
/-- The complex reverse is the unimodular reverse before the inverse phase diagonal. -/
theorem blockLiftUnits_eq_diagonal_mul (ψ : V → ℂˣ) :
    blockLiftUnits (s := s) β ψ =
      (diagonal fun a : V × s ↦ (((ψ a.1)⁻¹ : ℂˣ) : ℂ)) * blockLift β 1 := by
  ext a b
  rw [diagonal_mul, blockLiftUnits_apply, blockLift_apply]
  split_ifs <;> simp

/-- **Compression between complex block maps**: with `N` sites in every block and phases
`‖ψ‖ ≤ c₀`, `‖ψ⁻¹‖ ≤ c₁`, `‖Q A Q♯‖ ≤ c₀ c₁ ‖A‖`. -/
theorem l2_opNorm_blockAverageUnits_mul_mul_blockLiftUnits_le {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) {ψ : V → ℂˣ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) (hψ' : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (A : Matrix (V × s) (V × s) ℂ) :
    ‖blockAverageUnits β ψ * A * blockLiftUnits (s := s) β ψ‖ ≤ c₀ * c₁ * ‖A‖ := by
  set D₀ : Matrix (V × s) (V × s) ℂ := diagonal fun b : V × s ↦ (ψ b.1 : ℂ) with hD₀
  set D₁ : Matrix (V × s) (V × s) ℂ := diagonal fun a : V × s ↦ (((ψ a.1)⁻¹ : ℂˣ) : ℂ)
    with hD₁
  have h₀ : ‖D₀‖ ≤ c₀ := by
    rw [hD₀, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc₀).2 fun b ↦ hψ b.1
  have h₁ : ‖D₁‖ ≤ c₁ := by
    rw [hD₁, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc₁).2 fun b ↦ hψ' b.1
  rw [blockAverageUnits_eq_mul_diagonal, blockLiftUnits_eq_diagonal_mul, ← hD₀, ← hD₁]
  calc
    _ = ‖blockAverage β 1 * (D₀ * A * D₁) * blockLift (s := s) β 1‖ := by
      simp only [Matrix.mul_assoc]
    _ ≤ ‖D₀ * A * D₁‖ := l2_opNorm_blockAverage_mul_mul_blockLift_le β 1 hN0 hN _
    _ ≤ ‖D₀‖ * ‖A‖ * ‖D₁‖ :=
      (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ c₀ * ‖A‖ * c₁ := by gcongr
    _ = c₀ * c₁ * ‖A‖ := by ring

end BlockMaps

/-! ### The fine operator at a complex connection -/

section Fine

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The `L²` connection change of the complex chamber operator**: if the last-bond phases of
`z, z'` differ by at most `ε`, those of `z⁻¹, z'⁻¹` by at most `ε'`, and the spin rows of the last
hopping blocks of `γ` and of `-γᵀ` sum to at most `h`, `h'`, then
`‖𝒟(z) - 𝒟(z')‖ ≤ √((ε h)(ε' h'))` (Schur test; the columns are the rows of the transpose
`𝒟_{-γᵀ}(z⁻¹)`). -/
theorem l2_opNorm_chamberDiracC_sub_le {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ε ε' h h' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1)) -
      bondPhaseC p z' x (Fin.last (n + 1))‖ ≤ ε)
    (hz' : ∀ x, ‖bondPhaseC p z⁻¹ x (Fin.last (n + 1)) -
      bondPhaseC p z'⁻¹ x (Fin.last (n + 1))‖ ≤ ε')
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h') :
    ‖chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z'‖ ≤ Real.sqrt ((ε * h) * (ε' * h')) := by
  refine l2_opNorm_le_sqrt_mul_of_row_col_sum_le (mul_nonneg hε hh) (mul_nonneg hε' hh')
    (sum_norm_chamberDiracC_sub_le p γ w ρ M hε hz hhop) fun j ↦ ?_
  have h := sum_norm_chamberDiracC_sub_le p (fun ν ↦ -(γ ν)ᵀ) w ρ M hε' hz' hhop' j
  rw [← transpose_chamberDiracC, ← transpose_chamberDiracC, ← transpose_sub] at h
  simpa only [transpose_apply] using h

variable {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) (η b μ : ℝ)

/-- **The connection change of the fine operator** `R(z) = η⁻¹ ∑ᵢ Δᵢ(z) + μ`: for balanced
weights and `η > 0`, the bond-phase bounds of `l2_opNorm_chamberDiracC_sub_le` give
`‖R(z) - R(z')‖ ≤ η⁻¹ √((ε h)(ε' h'))`. -/
theorem l2_opNorm_fineOperatorC_sub_le (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ε ε' h h' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1)) -
      bondPhaseC p z' x (Fin.last (n + 1))‖ ≤ ε)
    (hz' : ∀ x, ‖bondPhaseC p z⁻¹ x (Fin.last (n + 1)) -
      bondPhaseC p z'⁻¹ x (Fin.last (n + 1))‖ ≤ ε')
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h)
    (hhop' : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h') :
    ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) -
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z' i + (μ : ℂ) • 1)‖ ≤
        η⁻¹ * Real.sqrt ((ε * h) * (ε' * h')) := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← chamberDiracC_eq_sum_bondDifferenceC p γ w ρ hwb,
    ← chamberDiracC_eq_sum_bondDifferenceC p γ w ρ hwb, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hη.le]
  exact mul_le_mul_of_nonneg_left
    (l2_opNorm_chamberDiracC_sub_le p γ w ρ _ hε hε' hh hh' hz hz' hhop hhop')
    (inv_nonneg.2 hη.le)

/-- At a `U(1)` connection the fine operator `R(u) = η⁻¹ ∑ᵢ Δᵢ(u) + μ` is accretive with constant
`μ`, for Hermitian spin matrices, `ρ ≥ 0`, nonnegative balanced weights and `η > 0`
(`[M] Lemma 2.10` at the massless mass `(ρ / 2) ∑ wᵢ`). -/
theorem mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    μ * ∑ a, ‖v a‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ
      (((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1) *ᵥ v)) := by
  have hD : ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i =
      chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u := by
    rw [← chamberDiracC_eq_sum_bondDifferenceC p γ w ρ hwb, chamberDiracC_coe]
  have h0 := mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec p u w ρ
    (ρ / 2 * ∑ i, w i) hγ hρ hw0 v
  rw [sub_self, zero_mul] at h0
  rw [hD, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, RCLike.re_to_complex, Complex.add_re, smul_eq_mul,
    smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hv : (star v ⬝ᵥ v).re = ∑ a, ‖v a‖ ^ 2 := re_star_dotProduct_self v
  rw [hv]
  have : 0 ≤ η⁻¹ * (star v ⬝ᵥ (chamberDirac p γ w ρ (ρ / 2 * ∑ i, w i) u *ᵥ v)).re :=
    mul_nonneg (inv_nonneg.2 hη.le) h0
  linarith

/-- **The fine inverse at a complex connection** (TPM1 `eq:interacting-complex-covariance`,
first step): if `‖R(z) - R(u)‖ ≤ μ / 2` for a `U(1)` connection `u`, then `R(z)` is invertible
and `‖R(z)⁻¹‖ ≤ 2 / μ`. -/
theorem isUnit_and_l2_opNorm_inv_fineOperatorC_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hμ : 0 < μ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hzu : ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) -
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
        μ / 2) :
    IsUnit ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) ∧
      ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)⁻¹‖ ≤ 2 / μ := by
  have hK : ∀ v : (X × SignedPerm (Fin (n + 1))) × s → ℂ, ∑ a, ‖v a‖ ^ 2 ≤ μ⁻¹ ^ 2 *
      ∑ a, ‖(((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i +
        (μ : ℂ) • 1) *ᵥ v) a‖ ^ 2 := fun v ↦ by
    have h := sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq hμ.le v
      (mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb hη u v)
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h
  have h := Matrix.isUnit_and_l2_opNorm_inv_le_of_l2_opNorm_sub_le (inv_nonneg.2 hμ.le) hK
    (by
      calc _ ≤ μ / 2 * μ⁻¹ := mul_le_mul_of_nonneg_right hzu (inv_nonneg.2 hμ.le)
        _ = 1 / 2 := by field_simp)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- **TPM1 `eq:interacting-complex-covariance`**: with equal blocks, averaging phases `‖ψ‖ ≤ c₀`,
`‖ψ⁻¹‖ ≤ c₁`, an invertible fine block operator `F_∞(z, ψ)` and `‖R(z) - R(u)‖ ≤ μ / 2` for a
`U(1)` connection `u`, the coarse operator `D_k(B)` is invertible,
`D_k(B)⁻¹ = b⁻¹ + Q R(z)⁻¹ Q♯` and `‖D_k(B)⁻¹‖ ≤ b⁻¹ + 2 c₀ c₁ / μ`. -/
theorem inv_coarseOperatorC_and_l2_opNorm_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hψ : ∀ x, ‖(ψ x : ℂ)‖ ≤ c₀)
    (hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hzu : ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) -
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
        μ / 2) :
    IsUnit (coarseOperatorC p γ w ρ β η b μ z ψ).det ∧
      (coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ = ((b : ℂ)⁻¹ • 1 : Matrix (B × s) (B × s) ℂ) +
        blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1) *
          ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)⁻¹ *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1) ∧
      ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹‖ ≤ b⁻¹ + 2 * c₀ * c₁ / μ := by
  obtain ⟨hRu, hRn⟩ := isUnit_and_l2_opNorm_inv_fineOperatorC_le p γ w ρ η μ hγ hρ hw0 hwb hη
    hμ z u hzu
  have hRd := (Matrix.isUnit_iff_isUnit_det _).1 hRu
  have hinv := ChamberDirac.inv_terminalCoarseMaps hb hRd hF
  have hD : IsUnit (coarseOperatorC p γ w ρ β η b μ z ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1
      ((ChamberDirac.isUnit_terminalCoarseMaps_iff hb.ne' hF).2 hRu)
  refine ⟨hD, hinv, ?_⟩
  rw [coarseOperatorC, hinv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_of_le_one_right (inv_nonneg.2 hb.le) Matrix.l2_opNorm_one_le
  · refine (l2_opNorm_blockAverageUnits_mul_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (Nat.mul_ne_zero hN0 Fintype.card_ne_zero) (card_filter_chamber_eq β hN) hc₀ hc₁
      (fun v ↦ hψ v.1) (fun v ↦ hψ' v.1) _).trans ?_
    calc c₀ * c₁ * ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1)⁻¹‖
        ≤ c₀ * c₁ * (2 / μ) := by gcongr
      _ = 2 * c₀ * c₁ / μ := by ring

/-- **Covariance rows at complex connections** (RRM1, proof of Proposition 6.1: "each row has sum
at most `4 ℓ_*³ g₁`"): under the hypotheses of `inv_coarseOperatorC_and_l2_opNorm_le`, every
row of `D_k(B)⁻¹` sums to at most `|B × s| (b⁻¹ + 2 c₀ c₁ / μ)`. -/
theorem sum_norm_inv_coarseOperatorC_apply_le (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hψ : ∀ x, ‖(ψ x : ℂ)‖ ≤ c₀)
    (hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hzu : ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) -
      ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
        μ / 2) (j : B × s) :
    ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ z ψ)⁻¹ j k‖ ≤
      Fintype.card (B × s) * (b⁻¹ + 2 * c₀ * c₁ / μ) := by
  have h := (inv_coarseOperatorC_and_l2_opNorm_le p γ w ρ β η b μ hγ hρ hw0 hwb hη hb hμ hN0
    hN z ψ hc₀ hc₁ hψ hψ' hF u hzu).2.2
  calc
    _ ≤ ∑ _k : B × s, (b⁻¹ + 2 * c₀ * c₁ / μ) :=
      sum_le_sum fun k _ ↦ (norm_apply_le_l2_opNorm _ j k).trans h
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### RRM1 Propositions 6.1 and 7.1 without covariance hypotheses -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x₀ : E} {r : ℝ}
  [LinearOrder (B × s)] {wt : (B × s) ×ₗ Fin 2 → ℝ} [Fact (∀ q, 0 < wt q)]

/-- **RRM1 Proposition 6.1 on the terminal density, near real connections**:
`exists_log_terminalDensity_ratio` with the covariance hypotheses discharged by TPM1
`eq:interacting-complex-covariance`. On the ball, the fine operator `R(z(x))` is within `μ / 2`
of the fine operator of a `U(1)` connection `u(x)`, the phases obey `‖ψ‖ ≤ c₀`, `‖ψ⁻¹‖ ≤ c₁`,
the blocks are equal, and the unbarred weights are at least `|B × s| (b⁻¹ + 2 c₀ c₁ / μ)`. -/
theorem exists_log_terminalDensity_ratio_of_near_real (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (hr : 0 < r) (εv : ℝ) (ℓ : ℕ) {ext : E → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    {V : E → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : AnalyticOnNhd ℂ ext (ball x₀ r))
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) (ball x₀ r))
    (hz0 : ∀ x ∈ ball x₀ r, ∀ l, z x l ≠ 0)
    (hψa : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) (ball x₀ r))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hψ : ∀ x ∈ ball x₀ r, ∀ v, ‖(ψ x v : ℂ)‖ ≤ c₀)
    (hψ' : ∀ x ∈ ball x₀ r, ∀ v, ‖(((ψ x v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (hF : ∀ x ∈ ball x₀ r, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    {u : E → CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hzu : ∀ x ∈ ball x₀ r,
      ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (z x) i + (μ : ℂ) • 1) -
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u x l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
          μ / 2)
    (hV : AnalyticOnNhd ℂ V (ball x₀ r))
    (hwt : ∀ j, Fintype.card (B × s) * (b⁻¹ + 2 * c₀ * c₁ / μ) ≤ wt (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ wt (toLex (j, 1)))
    (hVs : ∀ x ∈ ball x₀ r,
      ‖ExteriorAlgebra.WeightedEven.reweight _ 1 wt (V x)‖ < Real.log 2)
    (h₀ : (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det ≠ 0) :
    let R := fun x ↦ terminalDensity p γ w ρ β η b μ εv ℓ (ext x) (z x) (ψ x) (V x) /
      terminalDensity p γ w ρ β η b μ εv ℓ (ext x₀) (z x₀) (ψ x₀) (V x₀)
    AnalyticOnNhd ℂ R (ball x₀ r) ∧ (∀ x ∈ ball x₀ r, R x ≠ 0) ∧ R x₀ = 1 ∧
      ∃ G : E → ℂ, ContinuousOn G (ball x₀ r) ∧ AnalyticOnNhd ℂ G (ball x₀ r) ∧
        EqOn (Complex.exp ∘ G) R (ball x₀ r) ∧ G x₀ = 0 ∧
        ∀ G' : E → ℂ, ContinuousOn G' (ball x₀ r) →
          EqOn (Complex.exp ∘ G') R (ball x₀ r) → G' x₀ = 0 → EqOn G' G (ball x₀ r) :=
  exists_log_terminalDensity_ratio p γ w ρ β η b μ hr εv ℓ hext hz hz0 hψa hF hV
    (fun x hx ↦ (inv_coarseOperatorC_and_l2_opNorm_le p γ w ρ β η b μ hγ hρ hw0 hwb hη hb hμ
      hN0 hN (z x) (ψ x) hc₀ hc₁ (hψ x hx) (hψ' x hx) (isUnit_iff_ne_zero.2 (hF x hx)) (u x)
      (hzu x hx)).1)
    (fun x hx j ↦ (sum_norm_inv_coarseOperatorC_apply_le p γ w ρ β η b μ hγ hρ hw0 hwb hη hb
      hμ hN0 hN (z x) (ψ x) hc₀ hc₁ (hψ x hx) (hψ' x hx) (isUnit_iff_ne_zero.2 (hF x hx)) (u x)
      (hzu x hx) j).trans (hwt j))
    hbar hVs h₀

/-- **RRM1 Proposition 7.1 on the terminal density, near real connections**:
`norm_log_terminalDensity_ratio_sub_le` with the covariance hypotheses discharged as in
`exists_log_terminalDensity_ratio_of_near_real`. -/
theorem norm_log_terminalDensity_ratio_sub_le_of_near_real (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (hr : 0 < r) (εv : ℝ) (ℓ : ℕ) {ext : E → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    {V : E → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1}
    (hext : AnalyticOnNhd ℂ ext (ball x₀ r))
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) (ball x₀ r))
    (hz0 : ∀ x ∈ ball x₀ r, ∀ l, z x l ≠ 0)
    (hψa : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) (ball x₀ r))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hψ : ∀ x ∈ ball x₀ r, ∀ v, ‖(ψ x v : ℂ)‖ ≤ c₀)
    (hψ' : ∀ x ∈ ball x₀ r, ∀ v, ‖(((ψ x v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (hF : ∀ x ∈ ball x₀ r, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    {u : E → CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hzu : ∀ x ∈ ball x₀ r,
      ‖((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (z x) i + (μ : ℂ) • 1) -
        ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u x l : ℂ)) i + (μ : ℂ) • 1)‖ ≤
          μ / 2)
    (hV : AnalyticOnNhd ℂ V (ball x₀ r))
    (hwt : ∀ j, Fintype.card (B × s) * (b⁻¹ + 2 * c₀ * c₁ / μ) ≤ wt (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ wt (toLex (j, 1))) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hVε : ∀ x ∈ ball x₀ r,
      Real.exp ‖ExteriorAlgebra.WeightedEven.reweight _ 1 wt (V x)‖ - 1 ≤ ε)
    (h₀ : (coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) 1).det ≠ 0) {G gθ g₀ : E → ℂ}
    (hG : ContinuousOn G (ball x₀ r))
    (hGe : ∀ x ∈ ball x₀ r, Complex.exp (G x) =
      terminalDensity p γ w ρ β η b μ εv ℓ (ext x) (z x) (ψ x) (V x) /
        terminalDensity p γ w ρ β η b μ εv ℓ (ext x₀) (z x₀) (ψ x₀) (V x₀))
    (hG0 : G x₀ = 0) (hgθ : ContinuousOn gθ (ball x₀ r))
    (hgθe : ∀ x ∈ ball x₀ r, Complex.exp (gθ x) =
      (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x)).det /
        (coarseOperatorC p γ w ρ β η b μ (z x₀) (ψ x₀)).det)
    (hgθ0 : gθ x₀ = 0) {x : E} (hx : x ∈ ball x₀ r) :
    ‖G x - ((ext x - ext x₀) + g₀ x)‖ ≤ ‖gθ x - g₀ x‖ + 3 * ε :=
  norm_log_terminalDensity_ratio_sub_le p γ w ρ β η b μ hr εv ℓ hext hz hz0 hψa hF hV
    (fun x hx ↦ (inv_coarseOperatorC_and_l2_opNorm_le p γ w ρ β η b μ hγ hρ hw0 hwb hη hb hμ
      hN0 hN (z x) (ψ x) hc₀ hc₁ (hψ x hx) (hψ' x hx) (isUnit_iff_ne_zero.2 (hF x hx)) (u x)
      (hzu x hx)).1)
    (fun x hx j ↦ (sum_norm_inv_coarseOperatorC_apply_le p γ w ρ β η b μ hγ hρ hw0 hwb hη hb
      hμ hN0 hN (z x) (ψ x) hc₀ hc₁ (hψ x hx) (hψ' x hx) (isUnit_iff_ne_zero.2 (hF x hx)) (u x)
      (hzu x hx) j).trans (hwt j))
    hbar hε hVε h₀ hG hGe hG0 hgθ hgθe hgθ0 hx

end Fine

end AffineSignedPerm
