/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupScale

/-!
# The dual gradient of a functional on scaled fields

Along a finite family `e : η → V`, a functional `f` on `ScaledSup S` has the field
`∇f (i) = ∑_k f(δ_i e_k) e_k` (`ScaledSup.dualGradient`, into any scaled space on the same fields).

* `ScaledSup.apply_toFun_dualGradient_of_dual`: along a dual basis, the gradient for the pairing;
* `ScaledSup.norm_dualGradient_ofScale_le`: its weighted supremum norm `|·|_(-m)`.

Intended home: `GibbsMeasure/Mathlib/Analysis/Normed/Module/ScaledSup.lean` (with `ScaledSupData`).
-/

@[expose] public section

open Finset

variable {𝕜 ι κ κ' η V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

namespace ScaledSup

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] [Fintype η] [FiniteDimensional 𝕜 V]

/-- **The dual gradient** of a functional along `e`: `∇f (i) = ∑_k f(δ_i e_k) e_k`. -/
noncomputable def dualGradient (S : ScaledSupData 𝕜 ι κ V) (T : ScaledSupData 𝕜 ι κ' V)
    (e : η → V) : (ScaledSup S →L[𝕜] 𝕜) →L[𝕜] ScaledSup T :=
  (equiv T).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi fun i ↦
    ∑ k, (ContinuousLinearMap.apply 𝕜 𝕜 (ofFun S (Pi.single i (e k)))).smulRight (e k))

@[simp]
theorem toFun_dualGradient (S : ScaledSupData 𝕜 ι κ V) (T : ScaledSupData 𝕜 ι κ' V)
    (e : η → V) (f : ScaledSup S →L[𝕜] 𝕜) (i : ι) :
    toFun (dualGradient S T e f) i = ∑ k, f (ofFun S (Pi.single i (e k))) • e k := by
  simp [dualGradient]


/-- **Along a basis dual for a pairing, the dual gradient is the gradient for that pairing**: if
`β (e k) (e k') = δ_{k k'}`, then `β u (∇f (i)) = f(δ_i u)` for every `u`. -/
theorem apply_toFun_dualGradient_of_dual [DecidableEq η] (S : ScaledSupData 𝕜 ι κ V)
    (T : ScaledSupData 𝕜 ι κ' V) (e : Module.Basis η 𝕜 V) (β : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜)
    (hβ : ∀ k k', β (e k) (e k') = if k = k' then 1 else 0) (f : ScaledSup S →L[𝕜] 𝕜) (i : ι)
    (u : V) : β u (toFun (dualGradient S T e f) i) = f (ofFun S (Pi.single i u)) := by
  have hk : ∀ k, β u (e k) = e.repr u k := fun k ↦ by
    conv_lhs => rw [← e.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hβ, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hf : ∀ v : V, f (ofFun S (Pi.single i v)) =
      (f.toLinearMap ∘ₗ (equiv S).symm.toLinearMap ∘ₗ LinearMap.single 𝕜 (fun _ : ι ↦ V) i) v :=
    fun v ↦ rfl
  rw [toFun_dualGradient, map_sum, hf u]
  conv_rhs => rw [← e.sum_repr u, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, hk, ← hf, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **The weighted norm of the dual gradient**: if `|f(δ_i v)| ≤ c s(i)^{-m} ‖v‖` for every `i`
and `v`, then in the weighted supremum norm `|·|_(-m)`, `|∇f|_(-m) ≤ c ∑_k ‖e_k‖²`. -/
theorem norm_dualGradient_ofScale_le [IsEmpty κ'] (S : ScaledSupData 𝕜 ι κ V) {s : ι → ℝ}
    {hs : ∀ i, 0 < s i} {m : ℕ} {s' : κ' → ℝ} {hs' : ∀ k, 0 ≤ s' k} {m' : ℕ}
    {der : (ι → V) →ₗ[𝕜] (κ' → V)} (e : η → V) (f : ScaledSup S →L[𝕜] 𝕜) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i v, ‖f (ofFun S (Pi.single i v))‖ ≤ c * (s i ^ m)⁻¹ * ‖v‖) :
    ‖dualGradient S (ScaledSupData.ofScale s hs m s' hs' m' der) e f‖ ≤ c * ∑ k, ‖e k‖ ^ 2 := by
  have h0 : 0 ≤ c * ∑ k, ‖e k‖ ^ 2 := mul_nonneg hc (sum_nonneg fun k _ ↦ sq_nonneg _)
  refine (norm_ofFun_ofScale_le_iff_of_isEmpty
    (a := toFun (dualGradient S (ScaledSupData.ofScale s hs m s' hs' m' der) e f)) h0).2
    fun i ↦ ?_
  have hsi : 0 < s i ^ m := pow_pos (hs i) m
  rw [toFun_dualGradient]
  calc s i ^ m * ‖∑ k, f (ofFun S (Pi.single i (e k))) • e k‖
      ≤ s i ^ m * ∑ k, c * (s i ^ m)⁻¹ * ‖e k‖ * ‖e k‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ ?_))
          hsi.le
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hf i (e k)) (norm_nonneg _)
    _ = c * ∑ k, ‖e k‖ ^ 2 := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have e1 : s i ^ m * (c * (s i ^ m)⁻¹ * ‖e k‖ * ‖e k‖) =
            c * ‖e k‖ ^ 2 * (s i ^ m * (s i ^ m)⁻¹) := by ring
        rw [e1, mul_inv_cancel₀ hsi.ne', mul_one]

end ScaledSup

/-- info: 'ScaledSup.dualGradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.dualGradient

/-- info: 'ScaledSup.toFun_dualGradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.toFun_dualGradient

/-- info: 'ScaledSup.norm_dualGradient_ofScale_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.norm_dualGradient_ofScale_le

/-- info:
'ScaledSup.apply_toFun_dualGradient_of_dual'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ScaledSup.apply_toFun_dualGradient_of_dual
