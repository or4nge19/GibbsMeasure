/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchur

/-!
# The `k`-fold iterated penalty Schur complement and its uniform coercivity

For a tower of finite index types, averages `Q k` and penalties `b k`,
`Matrix.penaltySchurIter` recursively iterates the algebraic Schur expression: `D₀=A`,
`D_{k+1}=penaltySchur D_k (Q k) (b k)`; for Hermitian positive definite `A` and positive
penalties this is the effective quadratic operator of successive convergent Gaussian steps, with
factors independent of the final field omitted.

With `⟨u, w⟩ = star u ⬝ᵥ w`, `‖u‖² = Re ⟨u, u⟩` and a fine operator
with `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0` (not necessarily Hermitian):

* `Matrix.inv_mul_re_le_penaltySchurIter_of_le`: **the recursion of the constants** — for
  averages with `‖Q_k x‖² ≤ c_k ‖x‖²`, `c_k ≥ 0`, penalties `b_k > 0` and any sequence `m` with
  `μ⁻¹ ≤ m 0` and `b_k⁻¹ + c_k m_k ≤ m_{k+1}`, `(m k)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩` for every `k`;
* `Matrix.inv_add_mul_inv_mul_re_le_penaltySchurIter`: for `β ≤ b_k`, `β > 0`, and
  `‖Q_k x‖² ≤ c ‖x‖²`, `c ≥ 0`, the constant `m_k = β⁻¹ ∑_{j<k} c^j + c^k μ⁻¹`;
* `Matrix.inv_div_one_sub_add_pow_mul_inv_mul_re_le_penaltySchurIter` and
  `Matrix.inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter`: **uniformly in `k`** — for
  `c < 1`, `(β⁻¹ / (1 - c) + c^k μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩`, hence
  `(β⁻¹ / (1 - c) + μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩`: `μ_k⁻¹ ≤ β⁻¹ / (1 - c) + μ⁻¹`;
* `Matrix.penaltySchurIter_smul_one`: the constant `m_k` is attained at `A = μ`,
  `Q_k Q_kᴴ = c`, `b_k = β`: `D_k = m_k⁻¹`; `Matrix.penaltySchurIter_hadamard_two` is the
  witness on the constant tower `Fin 2` with the average `½ !![1, 1; 1, -1]` (`c = ½`).

Here `c` bounds squared norms in the chosen coordinates; for real `t≠0`, scalar rescaling obeys
`penaltySchur A (tQ) b = t⁻² penaltySchur A Q (t²b)`.

PROVISIONAL: the definition `Matrix.penaltySchurIter`.
-/

@[expose] public section

noncomputable section

open Finset RCLike

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {X : ℕ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- **The `k`-fold iterated penalty Schur complement** over the tower `X`: `D₀ = A` and
`D_{k+1} = penaltySchur D_k (Q k) (b k)`. -/
def penaltySchurIter (A : Matrix (X 0) (X 0) 𝕜) (Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜)
    (b : ℕ → ℝ) : ∀ k, Matrix (X k) (X k) 𝕜
  | 0 => A
  | k + 1 => penaltySchur (penaltySchurIter A Q b k) (Q k) (b k)

@[simp]
theorem penaltySchurIter_zero (A : Matrix (X 0) (X 0) 𝕜)
    (Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜) (b : ℕ → ℝ) : penaltySchurIter A Q b 0 = A :=
  rfl

@[simp]
theorem penaltySchurIter_succ (A : Matrix (X 0) (X 0) 𝕜)
    (Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜) (b : ℕ → ℝ) (k : ℕ) :
    penaltySchurIter A Q b (k + 1) =
      penaltySchur (penaltySchurIter A Q b k) (Q k) (b k) :=
  rfl

/-- **The recursion of the coercivity constants over `k` steps**: for a fine operator
with `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, averages with `‖Q_k x‖² ≤ c_k ‖x‖²`, `c_k ≥ 0`, penalties
`b_k > 0`, and a sequence `m` with `μ⁻¹ ≤ m 0` and `b_k⁻¹ + c_k m_k ≤ m_{k+1}`, the `k`-step
coarse operator has `(m k)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩`. -/
theorem inv_mul_re_le_penaltySchurIter_of_le {A : Matrix (X 0) (X 0) 𝕜}
    {Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜} {b c m : ℕ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x))) (hb : ∀ k, 0 < b k)
    (hc : ∀ k, 0 ≤ c k)
    (hQ : ∀ k x, re (star (Q k *ᵥ x) ⬝ᵥ (Q k *ᵥ x)) ≤ c k * re (star x ⬝ᵥ x))
    (hm₀ : μ⁻¹ ≤ m 0) (hm : ∀ k, (b k)⁻¹ + c k * m k ≤ m (k + 1)) :
    ∀ k (v : X k → 𝕜),
      (m k)⁻¹ * re (star v ⬝ᵥ v) ≤ re (star v ⬝ᵥ (penaltySchurIter A Q b k *ᵥ v)) := by
  have hpos : ∀ k, 0 < m k := by
    intro k
    induction k with
    | zero => exact (inv_pos.2 hμ).trans_le hm₀
    | succ k ih =>
      exact (add_pos_of_pos_of_nonneg (inv_pos.2 (hb k)) (mul_nonneg (hc k) ih.le)).trans_le
        (hm k)
  intro k
  induction k with
  | zero =>
    intro v
    rw [penaltySchurIter_zero]
    exact (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hμ hm₀)
      (re_star_dotProduct_nonneg v)).trans (hA v)
  | succ k ih =>
    intro v
    rw [penaltySchurIter_succ]
    have hk : 0 < (b k)⁻¹ + c k * m k :=
      add_pos_of_pos_of_nonneg (inv_pos.2 (hb k)) (mul_nonneg (hc k) (hpos k).le)
    have H := inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec (hb k)
      (inv_pos.2 (hpos k)) (hc k) ih (hQ k) v
    rw [inv_inv] at H
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hk (hm k)) (re_star_dotProduct_nonneg v)).trans H

/-- **The iterated constant**: for `β ≤ b_k`, `β > 0`, and averages with `‖Q_k x‖² ≤ c ‖x‖²`,
`c ≥ 0`, `(β⁻¹ ∑_{j<k} c^j + c^k μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩`. -/
theorem inv_add_mul_inv_mul_re_le_penaltySchurIter {A : Matrix (X 0) (X 0) 𝕜}
    {Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜} {b : ℕ → ℝ} {μ β c : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hc : 0 ≤ c) (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hb : ∀ k, β ≤ b k) (hQ : ∀ k x, re (star (Q k *ᵥ x) ⬝ᵥ (Q k *ᵥ x)) ≤ c * re (star x ⬝ᵥ x))
    (k : ℕ) (v : X k → 𝕜) :
    (β⁻¹ * ∑ j ∈ range k, c ^ j + c ^ k * μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchurIter A Q b k *ᵥ v)) := by
  have hrec : ∀ j, β⁻¹ * ∑ i ∈ range (j + 1), c ^ i + c ^ (j + 1) * μ⁻¹ =
      β⁻¹ + c * (β⁻¹ * ∑ i ∈ range j, c ^ i + c ^ j * μ⁻¹) := fun j ↦ by
    rw [geom_sum_succ, pow_succ]
    ring
  refine inv_mul_re_le_penaltySchurIter_of_le (c := fun _ ↦ c)
    (m := fun j ↦ β⁻¹ * ∑ i ∈ range j, c ^ i + c ^ j * μ⁻¹) hμ hA
    (fun j ↦ hβ.trans_le (hb j)) (fun _ ↦ hc) hQ (by simp) (fun j ↦ ?_) k v
  show (b j)⁻¹ + c * (β⁻¹ * ∑ i ∈ range j, c ^ i + c ^ j * μ⁻¹) ≤
    β⁻¹ * ∑ i ∈ range (j + 1), c ^ i + c ^ (j + 1) * μ⁻¹
  rw [hrec j]
  linarith [inv_anti₀ hβ (hb j)]

/-- **The `k`-step coarse operator is coercive uniformly in `k`**: for `0 ≤ c < 1`,
`(β⁻¹ / (1 - c) + c^k μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩`. -/
theorem inv_div_one_sub_add_pow_mul_inv_mul_re_le_penaltySchurIter {A : Matrix (X 0) (X 0) 𝕜}
    {Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜} {b : ℕ → ℝ} {μ β c : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hc : 0 ≤ c) (hc₁ : c < 1) (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hb : ∀ k, β ≤ b k) (hQ : ∀ k x, re (star (Q k *ᵥ x) ⬝ᵥ (Q k *ᵥ x)) ≤ c * re (star x ⬝ᵥ x))
    (k : ℕ) (v : X k → 𝕜) :
    (β⁻¹ / (1 - c) + c ^ k * μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchurIter A Q b k *ᵥ v)) := by
  have h1c : 1 - c ≠ 0 := (sub_pos.2 hc₁).ne'
  have hgeo : β⁻¹ + c * (β⁻¹ / (1 - c)) = β⁻¹ / (1 - c) := by
    rw [eq_div_iff h1c, add_mul, mul_assoc, div_mul_cancel₀ _ h1c]
    ring
  have hnn : 0 ≤ β⁻¹ / (1 - c) := div_nonneg (inv_pos.2 hβ).le (sub_pos.2 hc₁).le
  refine inv_mul_re_le_penaltySchurIter_of_le (c := fun _ ↦ c)
    (m := fun j ↦ β⁻¹ / (1 - c) + c ^ j * μ⁻¹) hμ hA (fun j ↦ hβ.trans_le (hb j))
    (fun _ ↦ hc) hQ ?_ (fun j ↦ ?_) k v
  · show μ⁻¹ ≤ β⁻¹ / (1 - c) + c ^ 0 * μ⁻¹
    rw [pow_zero, one_mul]
    linarith
  · show (b j)⁻¹ + c * (β⁻¹ / (1 - c) + c ^ j * μ⁻¹) ≤ β⁻¹ / (1 - c) + c ^ (j + 1) * μ⁻¹
    have h := inv_anti₀ hβ (hb j)
    calc (b j)⁻¹ + c * (β⁻¹ / (1 - c) + c ^ j * μ⁻¹)
        ≤ β⁻¹ + c * (β⁻¹ / (1 - c) + c ^ j * μ⁻¹) := by linarith
      _ = β⁻¹ / (1 - c) + c ^ (j + 1) * μ⁻¹ := by
        rw [mul_add, ← add_assoc, hgeo, pow_succ]
        ring

/-- **The uniform bound of the iterated constants**: for `0 ≤ c < 1`,
`(β⁻¹ / (1 - c) + μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D_k v⟩` for every `k`, i.e. the coercivity constants of the
iterated steps satisfy `μ_k⁻¹ ≤ β⁻¹ / (1 - c) + μ⁻¹`. -/
theorem inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter {A : Matrix (X 0) (X 0) 𝕜}
    {Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜} {b : ℕ → ℝ} {μ β c : ℝ} (hμ : 0 < μ) (hβ : 0 < β)
    (hc : 0 ≤ c) (hc₁ : c < 1) (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hb : ∀ k, β ≤ b k) (hQ : ∀ k x, re (star (Q k *ᵥ x) ⬝ᵥ (Q k *ᵥ x)) ≤ c * re (star x ⬝ᵥ x))
    (k : ℕ) (v : X k → 𝕜) :
    (β⁻¹ / (1 - c) + μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchurIter A Q b k *ᵥ v)) := by
  have h1c : 1 - c ≠ 0 := (sub_pos.2 hc₁).ne'
  have hgeo : β⁻¹ + c * (β⁻¹ / (1 - c)) = β⁻¹ / (1 - c) := by
    rw [eq_div_iff h1c, add_mul, mul_assoc, div_mul_cancel₀ _ h1c]
    ring
  have hnn : 0 ≤ β⁻¹ / (1 - c) := div_nonneg (inv_pos.2 hβ).le (sub_pos.2 hc₁).le
  have hμ' : c * μ⁻¹ ≤ μ⁻¹ := mul_le_of_le_one_left (inv_pos.2 hμ).le hc₁.le
  refine inv_mul_re_le_penaltySchurIter_of_le (c := fun _ ↦ c)
    (m := fun _ ↦ β⁻¹ / (1 - c) + μ⁻¹) hμ hA (fun j ↦ hβ.trans_le (hb j))
    (fun _ ↦ hc) hQ (show μ⁻¹ ≤ β⁻¹ / (1 - c) + μ⁻¹ by linarith) (fun j ↦ ?_) k v
  show (b j)⁻¹ + c * (β⁻¹ / (1 - c) + μ⁻¹) ≤ β⁻¹ / (1 - c) + μ⁻¹
  have h := inv_anti₀ hβ (hb j)
  calc (b j)⁻¹ + c * (β⁻¹ / (1 - c) + μ⁻¹) = (b j)⁻¹ + c * (β⁻¹ / (1 - c)) + c * μ⁻¹ := by ring
    _ ≤ β⁻¹ + c * (β⁻¹ / (1 - c)) + μ⁻¹ := by linarith
    _ = β⁻¹ / (1 - c) + μ⁻¹ := by rw [hgeo]

/-- **The iterated constant is attained**: for `A = μ`, averages with `Q_k Q_kᴴ = c` and the
penalties `b_k = β`, `μ, β > 0`, `c ≥ 0`, the `k`-step coarse operator is
`(β⁻¹ ∑_{j<k} c^j + c^k μ⁻¹)⁻¹`. -/
theorem penaltySchurIter_smul_one (Q : ∀ k, Matrix (X (k + 1)) (X k) 𝕜) {μ β c : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hc : 0 ≤ c) (hQ : ∀ k, Q k * (Q k)ᴴ = (c : 𝕜) • 1) (k : ℕ) :
    penaltySchurIter ((μ : 𝕜) • 1) Q (fun _ ↦ β) k =
      (((β⁻¹ * ∑ j ∈ range k, c ^ j + c ^ k * μ⁻¹)⁻¹ : ℝ) : 𝕜) • 1 := by
  have hrec : ∀ j, β⁻¹ * ∑ i ∈ range (j + 1), c ^ i + c ^ (j + 1) * μ⁻¹ =
      β⁻¹ + c * (β⁻¹ * ∑ i ∈ range j, c ^ i + c ^ j * μ⁻¹) := fun j ↦ by
    rw [geom_sum_succ, pow_succ]
    ring
  have hpos : ∀ j, 0 < β⁻¹ * ∑ i ∈ range j, c ^ i + c ^ j * μ⁻¹ := by
    intro j
    induction j with
    | zero => simpa using hμ
    | succ j ih =>
      rw [hrec j]
      exact add_pos_of_pos_of_nonneg (inv_pos.2 hβ) (mul_nonneg hc ih.le)
  induction k with
  | zero =>
    rw [penaltySchurIter_zero, sum_range_zero, mul_zero, zero_add, pow_zero, one_mul, inv_inv]
  | succ k ih =>
    rw [penaltySchurIter_succ, ih, penaltySchur_smul_one (Q k) hβ (inv_pos.2 (hpos k)) hc
      (hQ k), inv_inv, hrec k]

/-- **Witness**: on the constant tower `Fin 2` with the average `Q = ½ !![1, 1; 1, -1]`
(`Q Qᴴ = ½`), the fine operator `A = 1` and the penalties `b_k = 1`, the two-step coarse operator
is `4 / 7`. -/
theorem penaltySchurIter_hadamard_two :
    penaltySchurIter (X := fun _ ↦ Fin 2) (((1 : ℝ) : 𝕜) • 1)
        (fun _ ↦ (((1 / 2 : ℝ)) : 𝕜) • (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) 𝕜))
        (fun _ ↦ 1) 2 =
      (((4 / 7 : ℝ)) : 𝕜) • 1 := by
  have hH : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) 𝕜)ᴴ = !![1, 1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  have hHH : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) 𝕜) * !![1, 1; 1, -1] = (2 : 𝕜) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hQ : ∀ _ : ℕ, ((((1 / 2 : ℝ)) : 𝕜) • (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) 𝕜)) *
      ((((1 / 2 : ℝ)) : 𝕜) • (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) 𝕜))ᴴ =
        (((1 / 2 : ℝ)) : 𝕜) • 1 := fun _ ↦ by
    rw [conjTranspose_smul, RCLike.star_def, conj_ofReal, hH, Matrix.smul_mul, Matrix.mul_smul, hHH,
      smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  refine (penaltySchurIter_smul_one (X := fun _ ↦ Fin 2) _ one_pos one_pos (by norm_num) hQ
    2).trans ?_
  congr 2
  norm_num [sum_range_succ]

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.penaltySchurIter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter

/-- info:
'Matrix.penaltySchurIter_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter_zero

/-- info:
'Matrix.penaltySchurIter_succ' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter_succ

/-- info:
'Matrix.inv_mul_re_le_penaltySchurIter_of_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_mul_re_le_penaltySchurIter_of_le

/-- info:
'Matrix.inv_add_mul_inv_mul_re_le_penaltySchurIter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_mul_re_le_penaltySchurIter

/-- info:
'Matrix.inv_div_one_sub_add_pow_mul_inv_mul_re_le_penaltySchurIter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_div_one_sub_add_pow_mul_inv_mul_re_le_penaltySchurIter

/-- info:
'Matrix.inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter

/-- info:
'Matrix.penaltySchurIter_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter_smul_one

/-- info:
'Matrix.penaltySchurIter_hadamard_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchurIter_hadamard_two
