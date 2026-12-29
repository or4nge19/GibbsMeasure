/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurPosDef
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.CoarseComposition

/-!
# Two penalty Schur complements in succession

The first step of the iteration of the penalty Schur complement `Matrix.penaltySchur`: a fine
operator `A`, a first average `Q₁` with penalty `a`, and a second average `Q₂` with penalty `b`
acting on the coarse field of the first step. With `⟨u, w⟩ = star u ⬝ᵥ w`, `‖u‖² = Re ⟨u, u⟩`:

* `Matrix.inv_add_mul_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur`: **the harmonic
  recursion of the constants** — for `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, `‖Q₁ x‖² ≤ c₁ ‖x‖²`,
  `‖Q₂ y‖² ≤ c₂ ‖y‖²` and `a, b > 0`, the coarse operator of the first step is
  `μ₁`-accretive with `μ₁⁻¹ = a⁻¹ + c₁ μ⁻¹`, so the two-step operator
  `D₂ = penaltySchur (penaltySchur A Q₁ a) Q₂ b` has
  `(b⁻¹ + c₂ (a⁻¹ + c₁ μ⁻¹))⁻¹ ‖v‖² ≤ Re ⟨v, D₂ v⟩`;
* `Matrix.penaltySchur_smul_one_penaltySchur`: the recursion is attained at `A = μ`,
  `Q₁ Q₁ᴴ = c₁`, `Q₂ Q₂ᴴ = c₂`;
* `Matrix.penaltySchur_penaltySchur`: **two steps are one** — for a normalised second
  average `Q₂ Q₂ᴴ = 1` (the averages of the scaled metric), `D₂` is the coarse operator of the
  composite average `Q₂ Q₁` with the penalty `a b / (a + b)` (`Matrix.coarse_coarse_eq` with the
  reverse maps `Q₁ᴴ`, `Q₂ᴴ`; J. Dimock, Rev. Math. Phys. 25 (2013), 1330010, the composition of
  the averages `Q_{k+1} = Q Q_k` with the penalties `a_{k+1} = a a_k / (a + a_k)` before
  rescaling);
* `Matrix.inv_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur`: for `Q₂ Q₂ᴴ = 1` the
  recursion gives `((a b / (a + b))⁻¹ + c₁ μ⁻¹)⁻¹`, the one-step constant of the composite;
* `Matrix.PosDef.exists_pos_inv_add_mul_inv_add_mul_inv_mul_le_penaltySchur_penaltySchur`:
  for a real positive definite `A` the recursion holds with a proved `μ > 0`;
* For `a,b,μ>0`, `c₁≥0`, `μ`-accretive `A`, `‖Q₁x‖²≤c₁‖x‖²`, and `Q₂Q₂ᴴ=cI` with `c>0`,
  `Matrix.penaltySchur_penaltySchur_of_mul_conjTranspose_eq` identifies the two-step
  operator with `penaltySchur A (Q₂Q₁) (ab/(a+cb))`.
* Under those same hypotheses, the corresponding bound has coefficient
  `((ab/(a+cb))⁻¹+cc₁μ⁻¹)⁻¹`, using the squared-norm bound `cc₁` for `Q₂Q₁`.
  `Matrix.inv_inv_add_mul_mul_inv_mul_re_le_penaltySchur_penaltySchur_of_mul_conjTranspose_eq`

The `k`-step iteration over a tower of index types, with the recursion of the constants and their
uniform bound for averages that contract, is `Matrix.penaltySchurIter`
(`Matrix.inv_mul_re_le_penaltySchurIter_of_le`,
`Matrix.inv_div_one_sub_add_inv_mul_re_le_penaltySchurIter`).
-/

@[expose] public section

open Finset RCLike

namespace Matrix

variable {ι κ κ' 𝕜 : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ]
  [DecidableEq κ'] [RCLike 𝕜]

/-- **The harmonic recursion of the coercivity constants over two steps**: for a fine
operator with `μ ‖x‖² ≤ Re ⟨x, A x⟩` (not necessarily Hermitian), `μ > 0`, averages with
`‖Q₁ x‖² ≤ c₁ ‖x‖²` and `‖Q₂ y‖² ≤ c₂ ‖y‖²`, `c₁, c₂ ≥ 0`, and penalties `a, b > 0`, the two-step
coarse operator `D₂ = penaltySchur (penaltySchur A Q₁ a) Q₂ b` has
`(b⁻¹ + c₂ (a⁻¹ + c₁ μ⁻¹))⁻¹ ‖v‖² ≤ Re ⟨v, D₂ v⟩`. -/
theorem inv_add_mul_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur
    {A : Matrix ι ι 𝕜} {Q₁ : Matrix κ ι 𝕜} {Q₂ : Matrix κ' κ 𝕜} {a b μ c₁ c₂ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hμ : 0 < μ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hQ₁ : ∀ x, re (star (Q₁ *ᵥ x) ⬝ᵥ (Q₁ *ᵥ x)) ≤ c₁ * re (star x ⬝ᵥ x))
    (hQ₂ : ∀ y, re (star (Q₂ *ᵥ y) ⬝ᵥ (Q₂ *ᵥ y)) ≤ c₂ * re (star y ⬝ᵥ y)) (v : κ' → 𝕜) :
    (b⁻¹ + c₂ * (a⁻¹ + c₁ * μ⁻¹))⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchur (penaltySchur A Q₁ a) Q₂ b *ᵥ v)) := by
  have hμ₁ : 0 < (a⁻¹ + c₁ * μ⁻¹)⁻¹ := by positivity
  have H := inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec hb hμ₁ hc₂
    (inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec ha hμ hc₁ hA hQ₁) hQ₂ v
  rwa [inv_inv] at H

/-- **The recursion is attained**: for `A = μ`, `Q₁ Q₁ᴴ = c₁`, `Q₂ Q₂ᴴ = c₂`, `μ, a, b > 0`,
`c₁, c₂ ≥ 0`, the two-step coarse operator is `(b⁻¹ + c₂ (a⁻¹ + c₁ μ⁻¹))⁻¹`. -/
theorem penaltySchur_smul_one_penaltySchur (Q₁ : Matrix κ ι 𝕜) (Q₂ : Matrix κ' κ 𝕜)
    {a b μ c₁ c₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hQ₁ : Q₁ * Q₁ᴴ = (c₁ : 𝕜) • 1) (hQ₂ : Q₂ * Q₂ᴴ = (c₂ : 𝕜) • 1) :
    penaltySchur (penaltySchur ((μ : 𝕜) • 1) Q₁ a) Q₂ b =
      (((b⁻¹ + c₂ * (a⁻¹ + c₁ * μ⁻¹))⁻¹ : ℝ) : 𝕜) • 1 := by
  have hμ₁ : 0 < (a⁻¹ + c₁ * μ⁻¹)⁻¹ := by positivity
  rw [penaltySchur_smul_one Q₁ ha hμ hc₁ hQ₁, penaltySchur_smul_one Q₂ hb hμ₁ hc₂ hQ₂,
    inv_inv]

/-- **Two steps are one**: for a fine operator with `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`,
a first average with `‖Q₁ x‖² ≤ c₁ ‖x‖²`, a normalised second average `Q₂ Q₂ᴴ = 1` and penalties
`a, b > 0`, `penaltySchur (penaltySchur A Q₁ a) Q₂ b` is the coarse operator of the
composite average `Q₂ Q₁` with the penalty `a b / (a + b)`. -/
theorem penaltySchur_penaltySchur {A : Matrix ι ι 𝕜} {Q₁ : Matrix κ ι 𝕜}
    {Q₂ : Matrix κ' κ 𝕜} {a b μ c₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hc₁ : 0 ≤ c₁)
    (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hQ₁ : ∀ x, re (star (Q₁ *ᵥ x) ⬝ᵥ (Q₁ *ᵥ x)) ≤ c₁ * re (star x ⬝ᵥ x))
    (hQ₂ : Q₂ * Q₂ᴴ = 1) :
    penaltySchur (penaltySchur A Q₁ a) Q₂ b =
      penaltySchur A (Q₂ * Q₁) (a * b / (a + b)) := by
  have hF := isUnit_add_smul_conjTranspose_mul Q₁ ha.le hμ hA
  have hμ₁ : 0 < (a⁻¹ + c₁ * μ⁻¹)⁻¹ := by positivity
  have hK := isUnit_add_smul_conjTranspose_mul Q₂ hb.le hμ₁
    (inv_add_mul_inv_mul_re_le_re_star_dotProduct_penaltySchur_mulVec ha hμ hc₁ hA hQ₁)
  have ha' : (a : 𝕜) ≠ 0 := by exact_mod_cast ha.ne'
  have hab : (a : 𝕜) + (b : 𝕜) ≠ 0 := by exact_mod_cast (add_pos ha hb).ne'
  have H := coarse_coarse_eq (Q₂ := Q₂) (Q₂' := Q₂ᴴ) ha' hab hQ₂
    ((isUnit_iff_isUnit_det _).1 hF) ((isUnit_iff_isUnit_det _).1 hK)
  have hcast : (((a * b / (a + b) : ℝ)) : 𝕜) = (a : 𝕜) * (b : 𝕜) / ((a : 𝕜) + (b : 𝕜)) := by
    norm_cast
  unfold penaltySchur
  rw [hcast, conjTranspose_mul]
  exact H

/-- **The composite constant**: for a normalised second average `Q₂ Q₂ᴴ = 1` the recursion
gives the one-step constant of the composite average and penalty,
`((a b / (a + b))⁻¹ + c₁ μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D₂ v⟩`. -/
theorem inv_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur {A : Matrix ι ι 𝕜}
    {Q₁ : Matrix κ ι 𝕜} {Q₂ : Matrix κ' κ 𝕜} {a b μ c₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) (hc₁ : 0 ≤ c₁) (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hQ₁ : ∀ x, re (star (Q₁ *ᵥ x) ⬝ᵥ (Q₁ *ᵥ x)) ≤ c₁ * re (star x ⬝ᵥ x))
    (hQ₂ : Q₂ * Q₂ᴴ = 1) (v : κ' → 𝕜) :
    ((a * b / (a + b))⁻¹ + c₁ * μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchur (penaltySchur A Q₁ a) Q₂ b *ᵥ v)) := by
  have hQ₂' : ∀ y, re (star (Q₂ *ᵥ y) ⬝ᵥ (Q₂ *ᵥ y)) ≤ 1 * re (star y ⬝ᵥ y) :=
    re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq zero_le_one
      (by rw [RCLike.ofReal_one, one_smul]; exact hQ₂)
  have H := inv_add_mul_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur ha hb hμ hc₁
    zero_le_one hA hQ₁ hQ₂' v
  have he : b⁻¹ + 1 * (a⁻¹ + c₁ * μ⁻¹) = (a * b / (a + b))⁻¹ + c₁ * μ⁻¹ := by
    rw [inv_div, add_div, div_mul_cancel_left₀ ha.ne', div_mul_cancel_right₀ hb.ne']
    ring
  rwa [he] at H

/-- **Two steps from a real positive definite fine operator**, with the coercivity
constant proved: for averages with `‖Q₁ x‖² ≤ c₁ ‖x‖²`, `‖Q₂ y‖² ≤ c₂ ‖y‖²` and penalties
`a, b > 0` there is `μ > 0` with `μ ‖x‖² ≤ ⟨x, A x⟩` and
`(b⁻¹ + c₂ (a⁻¹ + c₁ μ⁻¹))⁻¹ ‖v‖² ≤ ⟨v, D₂ v⟩`. -/
theorem PosDef.exists_pos_inv_add_mul_inv_add_mul_inv_mul_le_penaltySchur_penaltySchur
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (Q₁ : Matrix κ ι ℝ) (Q₂ : Matrix κ' κ ℝ) {a b c₁ c₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hQ₁ : ∀ x, (Q₁ *ᵥ x) ⬝ᵥ (Q₁ *ᵥ x) ≤ c₁ * (x ⬝ᵥ x))
    (hQ₂ : ∀ y, (Q₂ *ᵥ y) ⬝ᵥ (Q₂ *ᵥ y) ≤ c₂ * (y ⬝ᵥ y)) :
    ∃ μ > 0, (∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) ∧
      ∀ v, (b⁻¹ + c₂ * (a⁻¹ + c₁ * μ⁻¹))⁻¹ * (v ⬝ᵥ v) ≤
        v ⬝ᵥ (penaltySchur (penaltySchur A Q₁ a) Q₂ b *ᵥ v) := by
  obtain ⟨μ, hμ, hA'⟩ := hA.exists_pos_mul_dotProduct_le
  refine ⟨μ, hμ, hA', fun v ↦ ?_⟩
  have hμ₁ : 0 < (a⁻¹ + c₁ * μ⁻¹)⁻¹ := by positivity
  have H := inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur hb hμ₁ hc₂
    (inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur ha hμ hc₁ hA' hQ₁) hQ₂ v
  rwa [inv_inv] at H

/-- **Two steps are one, for every normalisation of the second average**: for a fine
operator with `μ ‖x‖² ≤ Re ⟨x, A x⟩`, `μ > 0`, a first average with `‖Q₁ x‖² ≤ c₁ ‖x‖²`, a second
average with `Q₂ Q₂ᴴ = c`, `c > 0`, and penalties `a, b > 0`,
`penaltySchur (penaltySchur A Q₁ a) Q₂ b` is the coarse operator of the composite average
`Q₂ Q₁` with the penalty `a b / (a + c b)`. -/
theorem penaltySchur_penaltySchur_of_mul_conjTranspose_eq {A : Matrix ι ι 𝕜}
    {Q₁ : Matrix κ ι 𝕜} {Q₂ : Matrix κ' κ 𝕜} {a b μ c₁ c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : 0 < μ) (hc₁ : 0 ≤ c₁) (hc : 0 < c)
    (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hQ₁ : ∀ x, re (star (Q₁ *ᵥ x) ⬝ᵥ (Q₁ *ᵥ x)) ≤ c₁ * re (star x ⬝ᵥ x))
    (hQ₂ : Q₂ * Q₂ᴴ = (c : 𝕜) • 1) :
    penaltySchur (penaltySchur A Q₁ a) Q₂ b =
      penaltySchur A (Q₂ * Q₁) (a * b / (a + c * b)) := by
  obtain ⟨t, ht, htc⟩ : ∃ t : ℝ, 0 < t ∧ t ^ 2 = c :=
    ⟨Real.sqrt c, Real.sqrt_pos.2 hc, Real.sq_sqrt hc.le⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix κ' κ 𝕜, P = ((t⁻¹ : ℝ) : 𝕜) • Q₂ := ⟨_, rfl⟩
  have htP : (t : 𝕜) • P = Q₂ := by
    rw [hP, smul_smul, ← ofReal_mul, mul_inv_cancel₀ ht.ne', ofReal_one, one_smul]
  have hs : t⁻¹ * t⁻¹ * c = 1 := by
    rw [← htc, ← mul_inv, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 ht.ne')]
  have hs' : ((t⁻¹ : ℝ) : 𝕜) * ((t⁻¹ : ℝ) : 𝕜) * (c : 𝕜) = 1 := by exact_mod_cast hs
  have hPn : P * Pᴴ = 1 := by
    rw [hP, conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      hQ₂, smul_smul, smul_smul, hs', one_smul]
  have h1 : penaltySchur (penaltySchur A Q₁ a) Q₂ b =
      ((c⁻¹ : ℝ) : 𝕜) • penaltySchur (penaltySchur A Q₁ a) P (c * b) := by
    have h := penaltySchur_sq_mul (penaltySchur A Q₁ a) P b t
    rw [htP, htc] at h
    rw [h, smul_smul, ← ofReal_mul, inv_mul_cancel₀ hc.ne', ofReal_one, one_smul]
  have h2 := penaltySchur_penaltySchur ha (mul_pos hc hb) hμ hc₁ hA hQ₁ hPn
  have h3 := penaltySchur_sq_mul A (P * Q₁) (a * b / (a + c * b)) t
  have hpen : c * (a * b / (a + c * b)) = a * (c * b) / (a + c * b) := by ring
  rw [htc, hpen, ← Matrix.smul_mul, htP] at h3
  rw [h1, h2, h3, smul_smul, ← ofReal_mul, inv_mul_cancel₀ hc.ne', ofReal_one, one_smul]

/-- **The composite constant for every normalisation**: for `Q₂ Q₂ᴴ = c`, `c > 0`, the two-step
operator has `((a b / (a + c b))⁻¹ + c c₁ μ⁻¹)⁻¹ ‖v‖² ≤ Re ⟨v, D₂ v⟩`, the one-step constant of
the composite average (with `‖Q₂ Q₁ x‖² ≤ c c₁ ‖x‖²`) at the composite penalty. -/
theorem inv_inv_add_mul_mul_inv_mul_re_le_penaltySchur_penaltySchur_of_mul_conjTranspose_eq
    {A : Matrix ι ι 𝕜} {Q₁ : Matrix κ ι 𝕜} {Q₂ : Matrix κ' κ 𝕜} {a b μ c₁ c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hμ : 0 < μ) (hc₁ : 0 ≤ c₁) (hc : 0 < c)
    (hA : ∀ x, μ * re (star x ⬝ᵥ x) ≤ re (star x ⬝ᵥ (A *ᵥ x)))
    (hQ₁ : ∀ x, re (star (Q₁ *ᵥ x) ⬝ᵥ (Q₁ *ᵥ x)) ≤ c₁ * re (star x ⬝ᵥ x))
    (hQ₂ : Q₂ * Q₂ᴴ = (c : 𝕜) • 1) (v : κ' → 𝕜) :
    ((a * b / (a + c * b))⁻¹ + c * c₁ * μ⁻¹)⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ (penaltySchur (penaltySchur A Q₁ a) Q₂ b *ᵥ v)) := by
  have H := inv_add_mul_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur ha hb hμ hc₁
    hc.le hA hQ₁ (re_star_dotProduct_mulVec_le_of_mul_conjTranspose_eq hc.le hQ₂) v
  have he : b⁻¹ + c * (a⁻¹ + c₁ * μ⁻¹) = (a * b / (a + c * b))⁻¹ + c * c₁ * μ⁻¹ := by
    rw [inv_div, add_div, div_mul_cancel_left₀ ha.ne', mul_div_mul_right _ _ hb.ne']
    ring
  rwa [he] at H

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.penaltySchur_penaltySchur' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_penaltySchur

/-- info:
'Matrix.inv_add_mul_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_add_mul_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur

/-- info:
'Matrix.penaltySchur_smul_one_penaltySchur' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_smul_one_penaltySchur

/-- info:
'Matrix.penaltySchur_penaltySchur_of_mul_conjTranspose_eq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.penaltySchur_penaltySchur_of_mul_conjTranspose_eq

/-- info:
'Matrix.inv_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_inv_add_mul_inv_mul_re_le_penaltySchur_penaltySchur

/-- info:
'Matrix.PosDef.exists_pos_inv_add_mul_inv_add_mul_inv_mul_le_penaltySchur_penaltySchur'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.PosDef.exists_pos_inv_add_mul_inv_add_mul_inv_mul_le_penaltySchur_penaltySchur

/-- info:
'Matrix.inv_inv_add_mul_mul_inv_mul_re_le_penaltySchur_penaltySchur_of_mul_conjTranspose_eq'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.inv_inv_add_mul_mul_inv_mul_re_le_penaltySchur_penaltySchur_of_mul_conjTranspose_eq
