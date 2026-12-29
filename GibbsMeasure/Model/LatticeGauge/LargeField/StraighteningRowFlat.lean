/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowGauge

/-!
# The linearized straightened iterates against the flat ones

* `weightedColNorm_comp_sub_comp_le`: `‖P Q - P' Q'‖_col ≤ ‖P - P'‖_col ‖Q‖_col +
  ‖P'‖_col ‖Q - Q'‖_col`;
* `weightedColNorm_straightenedLinearization_succ_sub_one_le`: one step of the comparison with the
  flat iterates, at every background;
* `weightedColNorm_straightenedLinearization_sub_one_le`: at backgrounds `W_j = e^{i X_j}`,
  `‖X_j‖ ≤ β_j < r_st`, the kernel of `𝐐(W_{k-1}) ⋯ 𝐐(W_0) - 𝐒^k` has column norm at most
  `∏_j (ρ + K_st β_j) - ρ^k`, `ρ = L^{1-d}` (one flat factor replaced at a time);
* `prod_add_sub_pow_le_pow_mul_exp_sub_one`: that difference is at most `ρ^k (e^u - 1)`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- The flat field is `e^{i 0}`. -/
theorem expField_zero_form {X : Type*} :
    (expField fun l : LatticeLink X ι ↦ ((0 : LatticeLink X ι → tracelessSubmodule n) l :
      Matrix n n ℂ)) = 1 := by
  funext l
  apply Units.ext
  simp [coe_expField]

/-- **The flat linearized iterates have column norm at most `ρ^k`**, `ρ = L^{1-d}`. -/
theorem weightedColNorm_straightenedLinearization_one_le (m k : ℕ) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k
        (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)).restrictScalars
          ℝ)) : ℝ) ≤ ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k := by
  have h := weightedColNorm_straightenedLinearization_le_prod (K := m + k) (m := m)
    (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ))
    (fun j _ ↦ (complexBlockAverage_one_eq L (towerSize L N j)).symm) (fun _ ↦ 0) (β := fun _ ↦ 0)
    (fun _ _ _ ↦ expField_zero_form.symm)
    (fun _ _ _ ↦ ⟨by rw [norm_zero], straighteningRadius_pos _ L⟩) k le_rfl
  simpa [prod_const, Nat.card_Ioc] using h

omit [Nonempty n] in
/-- **The column norm of a difference of composites**: `‖P Q - P' Q'‖_col ≤ ‖P - P'‖_col ‖Q‖_col +
‖P'‖_col ‖Q - Q'‖_col` for complex-linear maps of forms. -/
theorem weightedColNorm_comp_sub_comp_le {M M' M'' : ℕ} [NeZero M] [NeZero M'] [NeZero M'']
    (P P' : Form ι n (ι → ZMod M') →L[ℂ] Form ι n (ι → ZMod M''))
    (Q Q' : Form ι n (ι → ZMod M) →L[ℂ] Form ι n (ι → ZMod M')) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((P.comp Q - P'.comp Q').restrictScalars ℝ)) : ℝ) ≤
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((P - P').restrictScalars ℝ)) : ℝ) *
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        (Q.restrictScalars ℝ)) : ℝ) +
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        (P'.restrictScalars ℝ)) : ℝ) *
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((Q - Q').restrictScalars ℝ)) : ℝ) := by
  have e : P.comp Q - P'.comp Q' = (P - P').comp Q + P'.comp (Q - Q') := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [e, ContinuousLinearMap.restrictScalars_add, measuredKernelOfCLM_one_add]
  refine (NNReal.coe_le_coe.2 Matrix.weightedColNorm_add_le).trans ?_
  rw [NNReal.coe_add]
  have h1 := NNReal.coe_le_coe.2 (Matrix.weightedColNorm_one_comp_le
    ((P - P').restrictScalars ℝ) (Q.restrictScalars ℝ))
  have h2 := NNReal.coe_le_coe.2 (Matrix.weightedColNorm_one_comp_le
    (P'.restrictScalars ℝ) ((Q - Q').restrictScalars ℝ))
  rw [NNReal.coe_mul] at h1 h2
  exact add_le_add h1 h2

omit [Nonempty n] in
/-- **One step of the comparison with the flat iterates**: at every background `U` of the level
`m + k + 1`, `‖𝐐_{k+1}(U) - 𝐒^{k+1}‖_col ≤ ‖𝐐_k(𝓜 U) - 𝐒^k‖_col ‖𝐐(U)‖_col +
‖𝐒^k‖_col ‖𝐐(U) - 𝐒‖_col`. -/
theorem weightedColNorm_straightenedLinearization_succ_sub_one_le (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m (k + 1) U -
        straightenedLinearization L N m (k + 1) 1).restrictScalars ℝ)) : ℝ) ≤
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U) -
          straightenedLinearization L N m k 1).restrictScalars ℝ)) : ℝ) *
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0).restrictScalars ℝ)) : ℝ) +
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization (ι := ι) (n := n) L N m k 1).restrictScalars ℝ)) : ℝ) *
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 -
          fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0).restrictScalars
            ℝ)) : ℝ) := by
  have hs1 : straightenedLinearization L N m (k + 1) U =
      (straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U)).comp
        (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0) := rfl
  have hs2 : straightenedLinearization (ι := ι) (n := n) L N m (k + 1) 1 =
      (straightenedLinearization L N m k 1).comp
        (fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0) := by
    rw [← complexBlockAverage_one_eq (ι := ι) (n := n) L (towerSize L N (m + k))]
    rfl
  have e : straightenedLinearization L N m (k + 1) U - straightenedLinearization L N m (k + 1) 1 =
      (straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U)).comp
        (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0) -
      (straightenedLinearization (ι := ι) (n := n) L N m k 1).comp
        (fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0) :=
    congrArg₂ (· - ·) hs1 hs2
  have G := weightedColNorm_comp_sub_comp_le (M := L * towerSize L N (m + k))
    (straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U))
    (straightenedLinearization (ι := ι) (n := n) L N m k 1)
    (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0)
    (fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0)
  exact (le_of_eq (congrArg (fun T : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) →L[ℂ]
      Form ι n (ι → ZMod (towerSize L N m)) ↦ (Matrix.weightedColNorm 1
        (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (T.restrictScalars ℝ)) : ℝ)) e)).trans G

/-- The arithmetic of one step: `D ≤ T - ρ^k`, `Q ≤ ρ + b`, `P ≤ ρ^k`, `S ≤ b` give
`D Q + P S ≤ T (ρ + b) - ρ^{k+1}`. -/
theorem mul_add_mul_le_mul_sub_pow_succ {D Q P S T ρ b : ℝ} {k : ℕ} (hD : D ≤ T - ρ ^ k)
    (hD0 : 0 ≤ D) (hQ : Q ≤ ρ + b) (hQ0 : 0 ≤ Q) (hP : P ≤ ρ ^ k) (hS : S ≤ b) (hS0 : 0 ≤ S)
    (hρ : 0 ≤ ρ) : D * Q + P * S ≤ T * (ρ + b) - ρ ^ (k + 1) := by
  have h1 := mul_le_mul hD hQ hQ0 (hD0.trans hD)
  have h2 := mul_le_mul hP hS hS0 (pow_nonneg hρ k)
  calc D * Q + P * S ≤ (T - ρ ^ k) * (ρ + b) + ρ ^ k * b := add_le_add h1 h2
    _ = T * (ρ + b) - ρ ^ (k + 1) := by ring

/-- **The linearized iterates against the flat ones in the column norm**: at backgrounds
`W j = 𝓜 (W (j + 1)) = e^{i X_j}`, `‖X_j‖ ≤ β_j < r_st` on the levels `m < j ≤ K`, the kernel of
`𝐐(W_{k-1}) ⋯ 𝐐(W_0) - 𝐒^k` has column norm at most `∏_{m < j ≤ m + k} (ρ + K_st β_j) - ρ^k`,
`ρ = L^{1-d}`. -/
theorem weightedColNorm_straightenedLinearization_sub_one_le {K m : ℕ}
    (W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    (hW : ∀ j < K, W j = complexBlockAverage L (towerSize L N j) (W (j + 1)))
    (X : (j : ℕ) → Form ι n (ι → ZMod (towerSize L N j))) {β : ℕ → ℝ}
    (hX : ∀ j, m < j → j ≤ K → W j = expField fun l ↦ (X j l : Matrix n n ℂ))
    (hβ : ∀ j, m < j → j ≤ K → ‖X j‖ ≤ β j ∧ β j < straighteningRadius (Fintype.card ι) L) :
    ∀ k, m + k ≤ K →
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m k (W (m + k)) -
          straightenedLinearization L N m k 1).restrictScalars ℝ)) : ℝ) ≤
      ∏ j ∈ Ioc m (m + k), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
        straighteningKernelConstant (Fintype.card ι) L * β j) -
        ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k := by
  have hK0 : 0 ≤ straighteningKernelConstant (Fintype.card ι) L := by
    unfold straighteningKernelConstant
    positivity
  have hρ0 : 0 ≤ (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  intro k
  induction k with
  | zero =>
    intro _
    have e0 : ∀ U : LatticeLink (ι → ZMod (towerSize L N (m + 0))) ι → (Matrix n n ℂ)ˣ,
        straightenedLinearization L N m 0 U = ContinuousLinearMap.id ℂ _ := fun _ ↦ rfl
    have hK : Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N m 0 (W (m + 0)) -
          straightenedLinearization L N m 0 1).restrictScalars ℝ) = 0 := by
      rw [e0, e0]
      ext x z v
      simp [Matrix.measuredKernelOfCLM_apply]
    rw [hK, Matrix.weightedColNorm_zero]
    simp
  | succ k ih =>
    intro hk
    have hstep := weightedColNorm_straightenedLinearization_succ_sub_one_le (L := L) (N := N) m k
      (W (m + k + 1))
    rw [← hW (m + k) (by omega)] at hstep
    have hb := hβ (m + k + 1) (by omega) (by omega)
    have hQ : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) (W (m + k + 1))) 0).restrictScalars
          ℝ)) : ℝ) ≤ (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
            straighteningKernelConstant (Fintype.card ι) L * β (m + k + 1) := by
      rw [hX (m + k + 1) (by omega) (by omega)]
      exact (weightedColNorm_straighteningKernel_le L (N := towerSize L N (m + k))
        (hb.1.trans_lt hb.2)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb.1 hK0))
    have hQS : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) (W (m + k + 1))) 0 -
          fderiv ℂ (straighteningStep (n := n) L (towerSize L N (m + k)) 1) 0).restrictScalars
            ℝ)) : ℝ) ≤ straighteningKernelConstant (Fintype.card ι) L * β (m + k + 1) := by
      rw [hX (m + k + 1) (by omega) (by omega)]
      exact (weightedColNorm_straighteningKernel_sub_le L (N := towerSize L N (m + k))
        (hb.1.trans_lt hb.2)).trans (mul_le_mul_of_nonneg_left hb.1 hK0)
    have hP1 := weightedColNorm_straightenedLinearization_one_le (L := L) (N := N) (ι := ι)
      (n := n) m k
    have hprod : ∏ j ∈ Ioc m (m + (k + 1)), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
        straighteningKernelConstant (Fintype.card ι) L * β j) =
        (∏ j ∈ Ioc m (m + k), ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
          straighteningKernelConstant (Fintype.card ι) L * β j)) *
        ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹ +
          straighteningKernelConstant (Fintype.card ι) L * β (m + k + 1)) :=
      prod_Ioc_succ_top (by omega : m ≤ m + k) _
    rw [hprod]
    exact hstep.trans (mul_add_mul_le_mul_sub_pow_succ (ih (by omega)) (NNReal.coe_nonneg _) hQ
      (NNReal.coe_nonneg _) hP1 hQS (NNReal.coe_nonneg _) hρ0)

/-- `∏_{t ∈ s} (ρ + κ_t) - ρ^{#s} ≤ ρ^{#s} (exp (ρ⁻¹ ∑_{t ∈ s} κ_t) - 1)` for `ρ > 0`,
`κ ≥ 0`. -/
theorem prod_add_sub_pow_le_pow_mul_exp_sub_one {s : Finset ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {κ : ℕ → ℝ} (hκ : ∀ t ∈ s, 0 ≤ κ t) :
    ∏ t ∈ s, (ρ + κ t) - ρ ^ s.card ≤ ρ ^ s.card * (Real.exp (ρ⁻¹ * ∑ t ∈ s, κ t) - 1) := by
  have h := prod_add_le_pow_mul_exp hρ hκ
  rw [mul_sub, mul_one]
  linarith

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.expField_zero_form' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.expField_zero_form

/-- info:
'LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_one_le

/-- info:
'LatticeGauge.LargeField.weightedColNorm_comp_sub_comp_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.weightedColNorm_comp_sub_comp_le

/-- info:
'LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_succ_sub_one_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_succ_sub_one_le

/-- info:
'LatticeGauge.LargeField.mul_add_mul_le_mul_sub_pow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mul_add_mul_le_mul_sub_pow_succ

/-- info:
'LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_sub_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.weightedColNorm_straightenedLinearization_sub_one_le

/-- info:
'LatticeGauge.LargeField.prod_add_sub_pow_le_pow_mul_exp_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.prod_add_sub_pow_le_pow_mul_exp_sub_one
