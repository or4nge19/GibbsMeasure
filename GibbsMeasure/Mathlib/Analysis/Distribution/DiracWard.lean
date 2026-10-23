/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracResolvent
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Ward identity and the resolvent expansion of the Dirac symbol

For a Clifford family `γ` on `F` and `M ≠ 0`, write `ŝ = diracSymbol γ M` for the symbol
`(M + 2πi γ·ξ)⁻¹`, `D = diracOp γ M` for `M + 2πi γ·ξ` and `Y(κ) = gaugeVertex γ κ = 2πi γ·κ`.
Since `D(u) - D(u - κ) = Y(κ)` (`diracOp_sub_diracOp`):

* **the Ward identity** `ŝ(u) Y(κ) ŝ(u - κ) = ŝ(u - κ) - ŝ(u)`
  (`ContinuousLinearMap.IsCliffordFamily.diracSymbol_mul_gaugeVertex_mul`);
* **the resolvent expansion** `ŝ(u - κ) = ∑_{n<N} (ŝ(u) Y(κ))ⁿ ŝ(u) + (ŝ(u) Y(κ))ᴺ ŝ(u - κ)`
  (`IsCliffordFamily.diracSymbol_sub_eq`, and `IsCliffordFamily.diracSymbol_sub_eq_two`);
* `d/dτ ŝ(v - τ κ) = ŝ Y(κ) ŝ` (`IsCliffordFamily.hasDerivAt_diracSymbol_sub_smul`, from
  `HasDerivAt.ringInverse`) and `ŝ` is smooth (`ContinuousLinearMap.contDiff_diracSymbol`).

The bounds `‖γ·ξ‖ ≤ ‖ξ‖`, `‖Y(κ)‖ ≤ 2π ‖κ‖`, `‖ŝ_1(v)‖ ≤ 2 (1 + ‖v‖)⁻¹` and Peetre's
`(1 + ‖v - w‖)⁻¹ ≤ (1 + ‖w‖) (1 + ‖v‖)⁻¹`, the scaling `ŝ_M(M v) = M⁻¹ ŝ_1(v)`
(`ContinuousLinearMap.diracSymbol_smul`) and the chirality reflection `U ŝ(v) U = ŝ(-v)`
(`ContinuousLinearMap.mul_diracSymbol_mul_eq_neg`) complete the list.

## Searches

Mathlib `d13f23b7` has no Dirac symbol; the carrier's `DiracResolvent` has the symbol, its
adjoint and its norm. No Ward identity or resolvent expansion of it exists in either.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace ComplexConjugate

namespace ContinuousLinearMap

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin d → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin d)

/-! ### The Clifford contraction is linear -/

omit [CompleteSpace F] in
theorem cliffordDot_add (ξ η : V) :
    cliffordDot γ (ξ + η) = cliffordDot γ ξ + cliffordDot γ η := by
  simp only [cliffordDot, PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

omit [CompleteSpace F] in
theorem cliffordDot_smul (c : ℝ) (ξ : V) :
    cliffordDot γ (c • ξ) = (c : ℂ) • cliffordDot γ ξ := by
  simp only [cliffordDot, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]

omit [CompleteSpace F] in
theorem cliffordDot_neg (ξ : V) : cliffordDot γ (-ξ) = -cliffordDot γ ξ := by
  simpa using cliffordDot_smul (γ := γ) (-1) ξ

omit [CompleteSpace F] in
theorem cliffordDot_sub (ξ η : V) :
    cliffordDot γ (ξ - η) = cliffordDot γ ξ - cliffordDot γ η := by
  rw [sub_eq_add_neg, cliffordDot_add, cliffordDot_neg, ← sub_eq_add_neg]

omit [CompleteSpace F] in
theorem cliffordDot_zero : cliffordDot γ (0 : V) = 0 := by
  simpa using cliffordDot_smul (γ := γ) 0 0

/-- The norm of `γ · ξ` is at most `‖ξ‖`: `(γ·ξ)† (γ·ξ) = ‖ξ‖²`. -/
theorem IsCliffordFamily.norm_cliffordDot_le (hγ : IsCliffordFamily γ) (ξ : V) :
    ‖cliffordDot γ ξ‖ ≤ ‖ξ‖ := by
  have h := norm_adjoint_comp_self (cliffordDot γ ξ)
  rw [hγ.adjoint_cliffordDot, ← mul_def, hγ.cliffordDot_mul_self] at h
  have h1 : ‖cliffordDot γ ξ‖ * ‖cliffordDot γ ξ‖ ≤ ‖ξ‖ * ‖ξ‖ := by
    rw [← h]
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← sq]
    exact mul_le_of_le_one_right (by positivity) norm_id_le
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 h1

/-! ### The Dirac operator symbol and its inverse -/

open Complex in
/-- The symbol `M + 2πi γ·ξ` of the Dirac operator `M + γ·∂`. -/
noncomputable def diracOp (γ : Fin d → F →L[ℂ] F) (M : ℝ) (ξ : V) : F →L[ℂ] F :=
  (M : ℂ) • 1 + (2 * Real.pi * I : ℂ) • cliffordDot γ ξ

open Complex in
/-- The gauge vertex `2πi γ·κ`. -/
noncomputable def gaugeVertex (γ : Fin d → F →L[ℂ] F) (κ : V) : F →L[ℂ] F :=
  (2 * Real.pi * I : ℂ) • cliffordDot γ κ

omit [CompleteSpace F] in
theorem gaugeVertex_add (κ κ' : V) :
    gaugeVertex γ (κ + κ') = gaugeVertex γ κ + gaugeVertex γ κ' := by
  rw [gaugeVertex, cliffordDot_add, smul_add, gaugeVertex, gaugeVertex]

omit [CompleteSpace F] in
theorem gaugeVertex_smul (c : ℝ) (κ : V) :
    gaugeVertex γ (c • κ) = (c : ℂ) • gaugeVertex γ κ := by
  rw [gaugeVertex, cliffordDot_smul, smul_comm, gaugeVertex]

omit [CompleteSpace F] in
theorem diracOp_sub_diracOp (M : ℝ) (u κ : V) :
    diracOp γ M u - diracOp γ M (u - κ) = gaugeVertex γ κ := by
  simp only [diracOp, gaugeVertex, cliffordDot_sub, smul_sub]
  abel

theorem IsCliffordFamily.diracOp_mul_diracSymbol (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (ξ : V) : diracOp γ M ξ * diracSymbol γ M ξ = 1 :=
  hγ.mul_diracSymbol hM ξ

open Complex in
theorem IsCliffordFamily.diracSymbol_mul_diracOp (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (ξ : V) : diracSymbol γ M ξ * diracOp γ M ξ = 1 := by
  have hc : Commute ((M : ℂ) • (1 : F →L[ℂ] F) - (2 * Real.pi * I : ℂ) • cliffordDot γ ξ)
      ((M : ℂ) • 1 + (2 * Real.pi * I : ℂ) • cliffordDot γ ξ) := by
    refine Commute.sub_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
    · exact (Commute.one_left _).smul_left _ |>.smul_right _
    · exact ((Commute.one_left _).smul_left _).smul_right _
    · exact ((Commute.one_right _).smul_left _).smul_right _
    · exact ((Commute.refl _).smul_left _).smul_right _
  have hc' : Commute (diracSymbol γ M ξ) (diracOp γ M ξ) := hc.smul_left _
  rw [hc'.eq]
  exact hγ.diracOp_mul_diracSymbol hM ξ

/-- **The Ward identity**: `ŝ(u) (2πi γ·κ) ŝ(u - κ) = ŝ(u - κ) - ŝ(u)`. -/
theorem IsCliffordFamily.diracSymbol_mul_gaugeVertex_mul (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (u κ : V) :
    diracSymbol γ M u * gaugeVertex γ κ * diracSymbol γ M (u - κ) =
      diracSymbol γ M (u - κ) - diracSymbol γ M u := by
  rw [← diracOp_sub_diracOp M u κ, mul_sub, sub_mul, hγ.diracSymbol_mul_diracOp hM, one_mul,
    mul_assoc, hγ.diracOp_mul_diracSymbol hM, mul_one]

/-- **The resolvent expansion**: `ŝ(u - κ) = ∑_{n<N} (ŝ(u) Y)ⁿ ŝ(u) + (ŝ(u) Y)ᴺ ŝ(u - κ)` with
`Y = 2πi γ·κ`. -/
theorem IsCliffordFamily.diracSymbol_sub_eq (hγ : IsCliffordFamily γ) {M : ℝ} (hM : M ≠ 0)
    (u κ : V) (N : ℕ) :
    diracSymbol γ M (u - κ) =
      ∑ n ∈ Finset.range N, (diracSymbol γ M u * gaugeVertex γ κ) ^ n * diracSymbol γ M u +
        (diracSymbol γ M u * gaugeVertex γ κ) ^ N * diracSymbol γ M (u - κ) := by
  have hW := hγ.diracSymbol_mul_gaugeVertex_mul hM u κ
  set a := diracSymbol γ M u * gaugeVertex γ κ
  set s := diracSymbol γ M u
  set s' := diracSymbol γ M (u - κ)
  have hstep : s' = s + a * s' := by rw [hW]; abel
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc, ← (show a ^ N * s' = a ^ N * s + a ^ (N + 1) * s' by
      conv_lhs => rw [hstep]
      rw [mul_add, pow_succ, mul_assoc (a ^ N) a s'])]
    exact ih

/-- The second-order resolvent expansion
`ŝ(u - κ) = ŝ(u) + ŝ(u) Y ŝ(u) + (ŝ(u) Y)² ŝ(u - κ)`. -/
theorem IsCliffordFamily.diracSymbol_sub_eq_two (hγ : IsCliffordFamily γ) {M : ℝ} (hM : M ≠ 0)
    (u κ : V) :
    diracSymbol γ M (u - κ) = diracSymbol γ M u +
      diracSymbol γ M u * gaugeVertex γ κ * diracSymbol γ M u +
        (diracSymbol γ M u * gaugeVertex γ κ) ^ 2 * diracSymbol γ M (u - κ) := by
  conv_lhs => rw [hγ.diracSymbol_sub_eq hM u κ 2]
  simp [Finset.sum_range_succ, add_assoc]

theorem norm_gaugeVertex_le (hγ : IsCliffordFamily γ) (κ : V) :
    ‖gaugeVertex γ κ‖ ≤ 2 * Real.pi * ‖κ‖ := by
  rw [gaugeVertex]
  refine (norm_smul_le _ _).trans ?_
  have h : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [h]
  exact mul_le_mul_of_nonneg_left (hγ.norm_cliffordDot_le κ) (by positivity)

omit [CompleteSpace F] in
theorem gaugeVertex_neg (κ : V) : gaugeVertex γ (-κ) = -gaugeVertex γ κ := by
  rw [gaugeVertex, cliffordDot_neg, smul_neg, gaugeVertex]

omit [CompleteSpace F] in
theorem gaugeVertex_zero : gaugeVertex γ (0 : V) = 0 := by
  rw [gaugeVertex, cliffordDot_zero, smul_zero]

/-- At unit mass, `‖ŝ(v)‖ ≤ 2 (1 + ‖v‖)⁻¹`. -/
theorem IsCliffordFamily.norm_diracSymbol_one_le (hγ : IsCliffordFamily γ) (v : V) :
    ‖diracSymbol γ 1 v‖ ≤ 2 * (1 + ‖v‖)⁻¹ := by
  have h := hγ.norm_diracSymbol_sq_le one_ne_zero v
  have hv := norm_nonneg v
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hle : (1 ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2 : ℝ)⁻¹ ≤ (2 * (1 + ‖v‖)⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, ← div_eq_mul_inv]
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (‖v‖ - 1), mul_le_mul_of_nonneg_right hpi (sq_nonneg ‖v‖)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans hle)

omit [CompleteSpace F] in
/-- **Peetre's inequality** for the weight `(1 + ‖v‖)⁻¹`. -/
theorem one_add_norm_sub_inv_le (v w : V) :
    (1 + ‖v - w‖)⁻¹ ≤ (1 + ‖w‖) * (1 + ‖v‖)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  have h := norm_le_norm_add_norm_sub' v w
  have h1 := norm_sub_rev v w
  nlinarith [norm_nonneg w, norm_nonneg (v - w)]

omit [CompleteSpace F] in
/-- **Scaling**: `ŝ_M(M v) = M⁻¹ ŝ_1(v)`. -/
theorem diracSymbol_smul {M : ℝ} (hM : 0 < M) (v : V) :
    diracSymbol γ M (M • v) = ((M⁻¹ : ℝ) : ℂ) • diracSymbol γ 1 v := by
  simp only [diracSymbol, norm_smul, Real.norm_of_nonneg hM.le, cliffordDot_smul, smul_smul,
    smul_sub, Complex.ofReal_one, one_smul]
  have hM' : M ≠ 0 := hM.ne'
  have hd : 0 < 1 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2 := by positivity
  have e1 : (M ^ 2 + 4 * Real.pi ^ 2 * (M * ‖v‖) ^ 2)⁻¹ =
      M⁻¹ ^ 2 * (1 ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2)⁻¹ := by
    field_simp
  rw [e1]
  congr 1
  · congr 1
    push_cast
    field_simp
  · congr 1
    push_cast
    field_simp

omit [CompleteSpace F] in
/-- **Chirality reverses the momentum**: `U ŝ(v) U = ŝ(-v)` if `U² = 1` and `U` anticommutes
with every `γ_μ`. -/
theorem mul_diracSymbol_mul_eq_neg {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (M : ℝ) (v : V) :
    U * diracSymbol γ M v * U = diracSymbol γ M (-v) := by
  have hD : U * cliffordDot γ v * U = cliffordDot γ (-v) := by
    rw [cliffordDot_neg]
    simp only [cliffordDot, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, hUγ, neg_mul, mul_assoc, hU2, mul_one, smul_neg]
  rw [diracSymbol, diracSymbol, norm_neg, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, hU2, mul_smul_comm, smul_mul_assoc, hD]

omit [CompleteSpace F] in
theorem diracOp_sub_smul (M : ℝ) (v κ : V) (τ : ℝ) :
    diracOp γ M (v - τ • κ) = diracOp γ M v - (τ : ℂ) • gaugeVertex γ κ := by
  simp only [diracOp, gaugeVertex, cliffordDot_sub, cliffordDot_smul, smul_sub, smul_smul]
  rw [mul_comm (2 * Real.pi * Complex.I : ℂ) (τ : ℂ)]
  abel

theorem IsCliffordFamily.isUnit_diracOp (hγ : IsCliffordFamily γ) {M : ℝ} (hM : M ≠ 0)
    (v : V) : IsUnit (diracOp γ M v) :=
  ⟨⟨_, _, hγ.diracOp_mul_diracSymbol hM v, hγ.diracSymbol_mul_diracOp hM v⟩, rfl⟩

theorem IsCliffordFamily.ringInverse_diracOp (hγ : IsCliffordFamily γ) {M : ℝ} (hM : M ≠ 0)
    (v : V) : Ring.inverse (diracOp γ M v) = diracSymbol γ M v := by
  have := Ring.inverse_unit
    (⟨_, _, hγ.diracOp_mul_diracSymbol hM v, hγ.diracSymbol_mul_diracOp hM v⟩ :
      (F →L[ℂ] F)ˣ)
  exact this

/-- **The derivative of the symbol along a line**:
`d/dτ ŝ(v - τ κ) = ŝ(v - τ κ) Y(κ) ŝ(v - τ κ)`. -/
theorem IsCliffordFamily.hasDerivAt_diracSymbol_sub_smul (hγ : IsCliffordFamily γ) {M : ℝ}
    (hM : M ≠ 0) (v κ : V) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ diracSymbol γ M (v - τ • κ))
      (diracSymbol γ M (v - τ • κ) * gaugeVertex γ κ * diracSymbol γ M (v - τ • κ)) τ := by
  have hD : HasDerivAt (fun τ : ℝ ↦ diracOp γ M (v - τ • κ)) (-gaugeVertex γ κ) τ := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ • gaugeVertex γ κ) ((1 : ℝ) • gaugeVertex γ κ) τ :=
      (hasDerivAt_id τ).smul_const _
    rw [one_smul] at h1
    have h2 := h1.const_sub (diracOp γ M v)
    convert h2 using 1
    funext τ
    rw [diracOp_sub_smul, ← Complex.coe_smul]
  have h := hD.ringInverse (hγ.isUnit_diracOp hM _)
  simp only [hγ.ringInverse_diracOp hM] at h
  convert h using 1
  noncomm_ring

omit [CompleteSpace F] in
theorem contDiff_diracSymbol (γ : Fin d → F →L[ℂ] F) {M : ℝ} (hM : M ≠ 0) {n : WithTop ℕ∞} :
    ContDiff ℝ n (diracSymbol γ M) := by
  unfold diracSymbol
  have hc : ContDiff ℝ n (cliffordDot γ) := by
    have : cliffordDot γ = fun ξ : V ↦ ∑ μ, (EuclideanSpace.proj μ ξ) • γ μ := by
      funext ξ
      simp [cliffordDot, Complex.coe_smul]
    rw [this]
    exact ContDiff.sum fun μ _ ↦
      ((EuclideanSpace.proj μ : V →L[ℝ] ℝ).contDiff (n := n)).smul contDiff_const
  have hinv : ContDiff ℝ n fun ξ : V ↦ (M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by
    refine ContDiff.inv ?_ fun ξ ↦ (diracSymbol_denom_pos hM ξ).ne'
    have : ContDiff ℝ n fun ξ : V ↦ ‖ξ‖ ^ 2 := contDiff_norm_sq ℝ
    fun_prop
  have hinv' : ContDiff ℝ n fun ξ : V ↦ (((M ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hinv
  exact hinv'.smul (contDiff_const.sub (hc.const_smul _))

end ContinuousLinearMap
