/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bilinear forms on matrices invariant under unitary conjugation

A complex bilinear form `B` on `n × n` complex matrices that is invariant under conjugation by the
unitary group, `B (u X u⋆) (u Y u⋆) = B X Y` (`Matrix.IsUnitaryConjInvariant`), is
`B X Y = b tr (X Y) + d tr X tr Y` for two constants (`Matrix.exists_eq_traceForm`,
`Matrix.traceForm`). In particular, on the traceless matrices it is a multiple of the trace form
(`Matrix.exists_eq_smul_trace_mul`). This is the step from global gauge invariance to the factor
`δ^{ab}` in T. Bałaban, CMP 109 (1987), (1.21). The colour space there is the Lie algebra of
`SU(n)`; conjugation by `SU(n)` and by `U(n)` coincide up to a scalar phase
(`Matrix.isUnitaryConjInvariant_of_specialUnitary`). Invariant linear forms are multiples of the
trace (`Matrix.exists_eq_mul_trace_of_conj_invariant`): the step from global gauge invariance to
`δE/δB(1) = 0` on traceless fields in CMP 109 (4.14).

The proof uses three kinds of unitary:
* **diagonal phases** `diag (e^{i θ})`. They multiply `B (E_ij, E_kl)` by
  `e^{i (θ_i - θ_j + θ_k - θ_l)}`, so the form vanishes on pairs of matrix units unless
  `{i, k} = {j, l}` (`apply_single_single_eq_zero`);
* **permutation matrices**, which make the surviving values depend only on the pattern
  (`apply_single_perm`);
* **the rotation by `π/4`** in a coordinate plane `{i, j}`. It conjugates `E_ii - E_jj` to
  `-(E_ij + E_ji)` (`planeRotation_mul_planeDiff_mul_star`), which forces
  `b = d_{ii} - d_{ij}`.
-/

@[expose] public section

open Complex

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Invariance under unitary conjugation** of a bilinear form on the `n × n` complex matrices. -/
def IsUnitaryConjInvariant (B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : Prop :=
  ∀ u ∈ unitaryGroup n ℂ, ∀ X Y, B (u * X * star u) (u * Y * star u) = B X Y

/-! ### Diagonal phases -/

section Diagonal

theorem star_exp_ofReal_mul_I (x : ℝ) : star (exp (x * I)) = exp (-(x * I)) := by
  rw [RCLike.star_def, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]

/-- A diagonal matrix of phases is unitary. -/
theorem diagonal_exp_mem_unitaryGroup (θ : n → ℝ) :
    diagonal (fun m ↦ exp (θ m * I)) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  convert diagonal_one with m
  rw [Pi.star_apply, star_exp_ofReal_mul_I, ← exp_add, add_neg_cancel, exp_zero]

theorem diagonal_mul_single_mul_star (d : n → ℂ) (i j : n) (c : ℂ) :
    diagonal d * single i j c * star (diagonal d) = single i j (d i * c * star (d j)) := by
  ext a b
  rw [star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb; simp
  · simp [hb]
  · simp [ha]
  · simp [ha]

/-- The integer charge `[i = r] - [j = r] + [k = r] - [l = r]` of a pair of matrix units under
the phase of the coordinate `r`. -/
def unitCharge {m : Type*} [DecidableEq m] (i j k l r : m) : ℤ :=
  (if i = r then 1 else 0) - (if j = r then 1 else 0) + (if k = r then 1 else 0) -
    (if l = r then 1 else 0)

omit [Fintype n] in
theorem exists_unitCharge_ne_zero {i j k l : n} (h : ¬((i = j ∧ k = l) ∨ (i = l ∧ j = k))) :
    ∃ r, unitCharge i j k l r ≠ 0 := by
  by_contra hall
  push Not at hall
  have hi := hall i
  have hk := hall k
  unfold unitCharge at hi hk
  rw [ite_eq_left (rfl : i = i)] at hi
  rw [ite_eq_left (rfl : k = k)] at hk
  apply h
  by_cases hji : j = i
  · subst hji
    left
    refine ⟨rfl, ?_⟩
    by_contra hkl
    have hlk : ¬l = k := fun h' ↦ hkl h'.symm
    rw [ite_eq_right hlk] at hk
    split_ifs at hk <;> omega
  · by_cases hli : l = i
    · subst hli
      right
      refine ⟨rfl, ?_⟩
      by_contra hjk
      rw [ite_eq_right hjk] at hk
      split_ifs at hk <;> omega
    · rw [ite_eq_right hji, ite_eq_right hli] at hi
      split_ifs at hi <;> omega

omit [Fintype n] in
theorem abs_unitCharge_le (i j k l r : n) : |unitCharge i j k l r| ≤ 2 := by
  unfold unitCharge
  split_ifs <;> norm_num

theorem exp_mul_I_ne_one {m : ℤ} (hm : m ≠ 0) (hm2 : |m| ≤ 2) :
    exp ((Real.pi / 4 * m : ℝ) * I) ≠ 1 := by
  intro h
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : ((Real.pi / 4 * m : ℝ) : ℂ) = z * (2 * Real.pi) := by
    have := congrArg (fun w ↦ w / I) hz
    simpa only [mul_div_assoc, div_self I_ne_zero, mul_one] using this
  have h2 : Real.pi / 4 * m = z * (2 * Real.pi) := by exact_mod_cast h1
  have h3 : (m : ℝ) = 8 * z := by
    have hpi := Real.pi_pos
    nlinarith
  have h4 : m = 8 * z := by exact_mod_cast h3
  rw [abs_le] at hm2
  omega

end Diagonal

variable {B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ} (hB : IsUnitaryConjInvariant B)
include hB

/-- **Phases kill the charged pairs**: `B (E_ij, E_kl) = 0` unless `{i, k} = {j, l}`. -/
theorem apply_single_single_eq_zero {i j k l : n} (h : ¬((i = j ∧ k = l) ∨ (i = l ∧ j = k))) :
    B (single i j 1) (single k l 1) = 0 := by
  obtain ⟨r, hr⟩ := exists_unitCharge_ne_zero h
  set θ : n → ℝ := fun m ↦ if m = r then Real.pi / 4 else 0
  set d : n → ℂ := fun m ↦ exp (θ m * I)
  have hu := hB _ (diagonal_exp_mem_unitaryGroup θ) (single i j 1) (single k l 1)
  rw [diagonal_mul_single_mul_star, diagonal_mul_single_mul_star] at hu
  have hs (a b : n) : single a b (d a * 1 * star (d b)) = (d a * star (d b)) • single a b 1 := by
    rw [smul_single, smul_eq_mul, mul_one, mul_one]
  rw [hs, hs] at hu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hu
  rw [← mul_assoc, mul_comm (d k * star (d l))] at hu
  have hphase : d i * star (d j) * (d k * star (d l)) =
      exp ((Real.pi / 4 * unitCharge i j k l r : ℝ) * I) := by
    simp only [d, star_exp_ofReal_mul_I, ← exp_add]
    congr 1
    simp only [θ, unitCharge]
    split_ifs <;> push_cast <;> ring
  rw [hphase] at hu
  have hne := exp_mul_I_ne_one hr (abs_unitCharge_le i j k l r)
  have : (exp ((Real.pi / 4 * unitCharge i j k l r : ℝ) * I) - 1) *
      B (single i j 1) (single k l 1) = 0 := by rw [sub_mul, hu, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- **Permutations**: `B (E_{σi σj}, E_{σk σl}) = B (E_ij, E_kl)`. -/
theorem apply_single_perm (σ : Equiv.Perm n) (i j k l : n) :
    B (single (σ i) (σ j) 1) (single (σ k) (σ l) 1) = B (single i j 1) (single k l 1) := by
  have hmem : (σ⁻¹).permMatrix ℂ ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, inv_inv,
      ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have hconj (a b : n) : (σ⁻¹).permMatrix ℂ * single a b 1 * star ((σ⁻¹).permMatrix ℂ) =
      single (σ a) (σ b) 1 := by
    rw [star_eq_conjTranspose, conjTranspose_permMatrix, inv_inv, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
      submatrix_submatrix]
    simp only [Function.comp_id, Function.id_comp, Equiv.Perm.inv_def]
    rw [submatrix_single_equiv]
    simp
  rw [← hB _ hmem (single i j 1) (single k l 1), hconj, hconj]

/-! ### The rotation by `π/4` in a coordinate plane -/

section Rotation

omit hB

variable (i j : n)

/-- `E_ii + E_jj`. -/
def planeProj : Matrix n n ℂ := single i i 1 + single j j 1

/-- `E_ij - E_ji`. -/
def planeTwist : Matrix n n ℂ := single i j 1 - single j i 1

/-- `E_ii - E_jj`. -/
def planeDiff : Matrix n n ℂ := single i i 1 - single j j 1

/-- `E_ij + E_ji`. -/
def planeSym : Matrix n n ℂ := single i j 1 + single j i 1

/-- `c = 1/√2`. -/
noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- **The rotation by `π/4` in the plane `{i, j}`**: `1 + (c - 1) (E_ii + E_jj) + c (E_ij - E_ji)`,
`c = 1/√2`. -/
noncomputable def planeRotation : Matrix n n ℂ :=
  1 + (invSqrtTwo - 1) • planeProj i j + invSqrtTwo • planeTwist i j

theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem star_invSqrtTwo : star invSqrtTwo = invSqrtTwo := by
  rw [invSqrtTwo, RCLike.star_def, conj_ofReal]

variable {i j} (hij : i ≠ j)
include hij

theorem planeProj_mul_planeProj : planeProj i j * planeProj i j = planeProj i j := by
  simp [planeProj, Matrix.mul_add, Matrix.add_mul, hij, hij.symm]

theorem planeProj_mul_planeTwist : planeProj i j * planeTwist i j = planeTwist i j := by
  simp [planeProj, planeTwist, Matrix.add_mul, Matrix.mul_sub, hij, hij.symm]

theorem planeTwist_mul_planeProj : planeTwist i j * planeProj i j = planeTwist i j := by
  simp [planeProj, planeTwist, Matrix.mul_add, Matrix.sub_mul, hij, hij.symm]
  abel

theorem planeTwist_mul_planeTwist : planeTwist i j * planeTwist i j = -planeProj i j := by
  simp [planeProj, planeTwist, Matrix.mul_sub, Matrix.sub_mul, hij, hij.symm]
  abel

theorem planeProj_mul_planeDiff : planeProj i j * planeDiff i j = planeDiff i j := by
  simp [planeProj, planeDiff, Matrix.add_mul, Matrix.mul_sub, hij, hij.symm]

theorem planeDiff_mul_planeProj : planeDiff i j * planeProj i j = planeDiff i j := by
  simp [planeProj, planeDiff, Matrix.mul_add, Matrix.sub_mul, hij, hij.symm]
  abel

theorem planeProj_mul_planeSym : planeProj i j * planeSym i j = planeSym i j := by
  simp [planeProj, planeSym, Matrix.add_mul, Matrix.mul_add, hij, hij.symm]

theorem planeTwist_mul_planeDiff : planeTwist i j * planeDiff i j = -planeSym i j := by
  simp [planeTwist, planeDiff, planeSym, Matrix.sub_mul, Matrix.mul_sub, hij, hij.symm]
  abel

theorem planeDiff_mul_planeTwist : planeDiff i j * planeTwist i j = planeSym i j := by
  simp [planeTwist, planeDiff, planeSym, Matrix.sub_mul, Matrix.mul_sub, hij, hij.symm]

theorem planeTwist_mul_planeSym : planeTwist i j * planeSym i j = planeDiff i j := by
  simp [planeTwist, planeDiff, planeSym, Matrix.sub_mul, Matrix.mul_add, hij, hij.symm]
  abel

theorem planeSym_mul_planeProj : planeSym i j * planeProj i j = planeSym i j := by
  simp [planeProj, planeSym, Matrix.add_mul, Matrix.mul_add, hij, hij.symm]
  abel

theorem planeSym_mul_planeTwist : planeSym i j * planeTwist i j = -planeDiff i j := by
  simp [planeTwist, planeDiff, planeSym, Matrix.add_mul, Matrix.mul_sub, hij, hij.symm]

omit [Fintype n] hij in
theorem star_planeRotation :
    star (planeRotation i j) =
      1 + (invSqrtTwo - 1) • planeProj i j - invSqrtTwo • planeTwist i j := by
  have hP : star (planeProj i j) = planeProj i j := by
    simp [planeProj, star_eq_conjTranspose, conjTranspose_single]
  have hJ : star (planeTwist i j) = -planeTwist i j := by
    simp [planeTwist, star_eq_conjTranspose, conjTranspose_single]
  have h1 : star (1 : Matrix n n ℂ) = 1 := (star_eq_conjTranspose 1).trans conjTranspose_one
  simp only [planeRotation, star_add, star_smul, star_sub, star_invSqrtTwo, hP, hJ, h1,
    star_one ℂ]
  rw [smul_neg, ← sub_eq_add_neg]

/-- **The rotation is unitary.** -/
theorem planeRotation_mem_unitaryGroup : planeRotation i j ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_planeRotation, planeRotation]
  have hc : invSqrtTwo * invSqrtTwo = 1 / 2 := invSqrtTwo_mul_self
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, planeProj_mul_planeProj hij,
    planeProj_mul_planeTwist hij, planeTwist_mul_planeProj hij, planeTwist_mul_planeTwist hij]
  match_scalars <;> first
    | linear_combination (2 : ℂ) * hc | linear_combination (4 : ℂ) * hc | ring

/-- **The rotation turns `E_ii - E_jj` into `-(E_ij + E_ji)`.** -/
theorem planeRotation_mul_planeDiff_mul_star :
    planeRotation i j * planeDiff i j * star (planeRotation i j) = -planeSym i j := by
  rw [star_planeRotation, planeRotation]
  have hc : invSqrtTwo * invSqrtTwo = 1 / 2 := invSqrtTwo_mul_self
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    smul_mul_assoc, mul_smul_comm, Matrix.neg_mul, planeProj_mul_planeDiff hij,
    planeDiff_mul_planeProj hij, planeTwist_mul_planeDiff hij, planeDiff_mul_planeTwist hij,
    planeSym_mul_planeProj hij, planeSym_mul_planeTwist hij]
  match_scalars <;> first
    | linear_combination (2 : ℂ) * hc | linear_combination (-2 : ℂ) * hc
    | linear_combination (4 : ℂ) * hc | linear_combination (-4 : ℂ) * hc | ring

end Rotation

/-! ### The invariant forms -/

omit [Fintype n] [DecidableEq n] hB in
theorem exists_perm_apply_apply {i₀ j₀ a c : n} (h₀ : i₀ ≠ j₀) (h : a ≠ c) :
    ∃ σ : Equiv.Perm n, σ i₀ = a ∧ σ j₀ = c := by
  classical
  set τ := Equiv.swap i₀ a
  have hτ : τ j₀ ≠ a := fun h' ↦ h₀ (τ.injective (h'.trans (Equiv.swap_apply_left i₀ a).symm)).symm
  refine ⟨Equiv.swap (τ j₀) c * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτ.symm h]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

omit hB

/-- The bilinear form `(X, Y) ↦ b tr (X Y) + d tr X tr Y`. -/
def traceForm (b d : ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun X Y ↦ b * (X * Y).trace + d * X.trace * Y.trace)
    (fun X X' Y ↦ by simp only [Matrix.add_mul, trace_add]; ring)
    (fun c X Y ↦ by simp only [smul_mul_assoc, trace_smul, smul_eq_mul]; ring)
    (fun X Y Y' ↦ by simp only [Matrix.mul_add, trace_add]; ring)
    (fun c X Y ↦ by simp only [mul_smul_comm, trace_smul, smul_eq_mul]; ring)

theorem traceForm_apply (b d : ℂ) (X Y : Matrix n n ℂ) :
    traceForm b d X Y = b * (X * Y).trace + d * X.trace * Y.trace :=
  rfl

theorem traceForm_single (b d : ℂ) (i j k l : n) :
    traceForm b d (single i j 1) (single k l 1) =
      (if j = k ∧ i = l then b else 0) + (if i = j ∧ k = l then d else 0) := by
  rw [traceForm_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [single_mul_single_same, mul_one]
    by_cases hil : i = l
    · subst hil
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · by_cases hij : i = j
      · subst hij; simp [hil]
      · simp [hij, hil]
  · rw [single_mul_single_of_ne (c := (1 : ℂ)) i j k hjk]
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl; simp [hjk]
      · simp [hjk, hkl]
    · simp [hjk, hij]

include hB

/-- **Unitarily invariant bilinear forms on matrices**: `B X Y = b tr (X Y) + d tr X tr Y`. -/
theorem exists_eq_traceForm : ∃ b d : ℂ, B = traceForm b d := by
  by_cases hn : ∃ i₀ j₀ : n, i₀ ≠ j₀
  · obtain ⟨i₀, j₀, h₀⟩ := hn
    set β := B (single i₀ j₀ 1) (single j₀ i₀ 1)
    set δ := B (single i₀ i₀ 1) (single j₀ j₀ 1)
    set γ := B (single i₀ i₀ 1) (single i₀ i₀ 1)
    -- the rotation relates the three values
    have hrot : β = γ - δ := by
      have hu := hB _ (planeRotation_mem_unitaryGroup h₀) (planeDiff i₀ j₀) (planeDiff i₀ j₀)
      rw [planeRotation_mul_planeDiff_mul_star h₀] at hu
      simp only [map_neg, LinearMap.neg_apply, neg_neg] at hu
      have hsym : B (planeSym i₀ j₀) (planeSym i₀ j₀) = 2 * β := by
        simp only [planeSym, map_add, LinearMap.add_apply]
        rw [apply_single_single_eq_zero hB (i := i₀) (j := j₀) (k := i₀) (l := j₀)
            (by simp [h₀, h₀.symm]),
          apply_single_single_eq_zero hB (i := j₀) (j := i₀) (k := j₀) (l := i₀)
            (by simp [h₀, h₀.symm])]
        have := apply_single_perm hB (Equiv.swap i₀ j₀) i₀ j₀ j₀ i₀
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
        rw [this]
        ring
      have hdiff : B (planeDiff i₀ j₀) (planeDiff i₀ j₀) = 2 * (γ - δ) := by
        simp only [planeDiff, map_sub, LinearMap.sub_apply]
        have h1 := apply_single_perm hB (Equiv.swap i₀ j₀) i₀ i₀ i₀ i₀
        have h2 := apply_single_perm hB (Equiv.swap i₀ j₀) i₀ i₀ j₀ j₀
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
        rw [h1, h2]
        ring
      rw [hsym, hdiff] at hu
      linear_combination hu / 2
    refine ⟨β, δ, LinearMap.ext_basis (stdBasis ℂ n n) (stdBasis ℂ n n) fun p q ↦ ?_⟩
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    rw [stdBasis_eq_single, stdBasis_eq_single, traceForm_single]
    by_cases h1 : i = j ∧ k = l
    · obtain ⟨rfl, rfl⟩ := h1
      by_cases hik : i = k
      · subst hik
        have hc : i ≠ if i = j₀ then i₀ else j₀ := by
          split_ifs with h
          · rw [h]; exact h₀.symm
          · exact h
        obtain ⟨σ, hσ, -⟩ := exists_perm_apply_apply (a := i) h₀ hc
        have := apply_single_perm hB σ i₀ i₀ i₀ i₀
        rw [hσ] at this
        rw [this, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, hrot]
        ring
      · obtain ⟨σ, hσ, hσ'⟩ := exists_perm_apply_apply h₀ hik
        have := apply_single_perm hB σ i₀ i₀ j₀ j₀
        rw [hσ, hσ'] at this
        rw [this, ite_eq_right (fun h ↦ hik h.1), ite_eq_left ⟨rfl, rfl⟩, zero_add]
    · by_cases h2 : j = k ∧ i = l
      · obtain ⟨rfl, rfl⟩ := h2
        have hij : i ≠ j := fun h ↦ h1 ⟨h, h.symm⟩
        obtain ⟨σ, hσ, hσ'⟩ := exists_perm_apply_apply h₀ hij
        have := apply_single_perm hB σ i₀ j₀ j₀ i₀
        rw [hσ, hσ'] at this
        rw [this, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h1, add_zero]
      · rw [apply_single_single_eq_zero hB (by tauto), ite_eq_right h2, ite_eq_right h1, add_zero]
  · push Not at hn
    by_cases hne : Nonempty n
    · obtain ⟨a⟩ := hne
      refine ⟨0, B (single a a 1) (single a a 1),
        LinearMap.ext_basis (stdBasis ℂ n n) (stdBasis ℂ n n) fun p q ↦ ?_⟩
      obtain ⟨i, j⟩ := p
      obtain ⟨k, l⟩ := q
      obtain rfl := hn i a
      obtain rfl := hn j i
      obtain rfl := hn k j
      obtain rfl := hn l k
      rw [stdBasis_eq_single, traceForm_single]
      simp
    · rw [not_nonempty_iff] at hne
      exact ⟨0, 0, LinearMap.ext_basis (stdBasis ℂ n n) (stdBasis ℂ n n) fun p ↦ isEmptyElim p.1⟩

/-- **On the traceless matrices an invariant form is a multiple of the trace form**:
`B X Y = b tr (X Y)` whenever `tr Y = 0` (the factor `δ^{ab}` of CMP 109 (1.21)). -/
theorem exists_eq_smul_trace_mul : ∃ b : ℂ, ∀ X Y : Matrix n n ℂ, Y.trace = 0 →
    B X Y = b * (X * Y).trace := by
  obtain ⟨b, d, h⟩ := exists_eq_traceForm hB
  exact ⟨b, fun X Y hY ↦ by rw [h, traceForm_apply, hY, mul_zero, add_zero]⟩

omit hB

/-- **`SU(n)` and `U(n)` conjugations agree**: a form invariant under conjugation by the special
unitary group is invariant under conjugation by the unitary group (rescale `u` by an `n`-th root
of `(det u)⁻¹`, a phase). -/
theorem isUnitaryConjInvariant_of_specialUnitary
    (hB : ∀ u ∈ specialUnitaryGroup n ℂ, ∀ X Y, B (u * X * star u) (u * Y * star u) = B X Y) :
    IsUnitaryConjInvariant B := by
  intro u hu X Y
  rcases isEmpty_or_nonempty n with hn | hn
  · have hX : u * X * star u = X := Subsingleton.elim _ _
    have hY : u * Y * star u = Y := Subsingleton.elim _ _
    rw [hX, hY]
  have hcard : 0 < Fintype.card n := Fintype.card_pos
  have hdet : ‖u.det‖ = 1 := by
    have h1 := congrArg det (mem_unitaryGroup_iff.1 hu)
    rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, RCLike.star_def,
      mul_conj] at h1
    have h2 : normSq u.det = 1 := by exact_mod_cast h1
    rw [normSq_eq_norm_sq] at h2
    nlinarith [norm_nonneg u.det]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (u.det)⁻¹ hcard
  have hcn : ‖c‖ = 1 := by
    have h1 : ‖c‖ ^ Fintype.card n = 1 := by rw [← norm_pow, hc, norm_inv, hdet, inv_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hcard.ne').1 h1
  have hcc : c * star c = 1 := by
    rw [RCLike.star_def, mul_conj, normSq_eq_norm_sq, hcn]
    simp
  have hw : c • u ∈ specialUnitaryGroup n ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 hu,
        hcc, one_smul]
    · rw [det_smul, hc, inv_mul_cancel₀]
      intro h0
      rw [h0, norm_zero] at hdet
      exact zero_ne_one hdet
  have hconj (Z : Matrix n n ℂ) : c • u * Z * star (c • u) = u * Z * star u := by
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      hcc, one_smul]
  rw [← hB _ hw X Y, hconj, hconj]


/-- **Unitarily invariant linear forms on matrices are multiples of the trace**:
`ℓ (u X u⋆) = ℓ X` for every unitary `u` gives `ℓ = c tr`. -/
theorem exists_eq_mul_trace_of_conj_invariant (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (hℓ : ∀ u ∈ unitaryGroup n ℂ, ∀ X, ℓ (u * X * star u) = ℓ X) :
    ∃ c : ℂ, ∀ X, ℓ X = c * X.trace := by
  set B : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun X Y ↦ ℓ (X * Y)) (fun X X' Y ↦ by rw [Matrix.add_mul, map_add])
      (fun c X Y ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul])
      (fun X Y Y' ↦ by rw [Matrix.mul_add, map_add])
      (fun c X Y ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])
  have hB : IsUnitaryConjInvariant B := fun u hu X Y ↦ by
    change ℓ (u * X * star u * (u * Y * star u)) = ℓ (X * Y)
    have hu' : star u * u = 1 := mem_unitaryGroup_iff'.1 hu
    rw [show u * X * star u * (u * Y * star u) = u * (X * Y) * star u by
      calc u * X * star u * (u * Y * star u) = u * X * (star u * u) * Y * star u := by
            simp only [Matrix.mul_assoc]
        _ = u * (X * Y) * star u := by rw [hu', Matrix.mul_one, Matrix.mul_assoc u X Y],
      hℓ u hu]
  obtain ⟨b, d, h⟩ := exists_eq_traceForm hB
  refine ⟨b + d * (Fintype.card n : ℂ), fun X ↦ ?_⟩
  have := congrArg (fun F ↦ F X 1) h
  simp only [traceForm_apply, Matrix.mul_one, trace_one] at this
  change ℓ (X * 1) = _ at this
  rw [Matrix.mul_one] at this
  rw [this]
  ring

end Matrix
