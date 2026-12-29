/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# Coercivity of a gauge-fixed form from a gauge slice

Let `X : Λ → V` be the derivative of the gauge directions (`V` the fields, `Λ` the gauge
functions), `C : V → P` a curvature, `Q : V → B` an averaging with weights `W ≥ 0`, and `R` a star
projection on `Λ`. The **gauge-fixed form**

  `h(A) = ‖C A‖² + ‖R Xᴴ A‖² + ∑_b W_b ‖(Q A)_b‖²`

is the quadratic form of `Cᴴ C + X R Xᴴ + Qᴴ W Q` (`re_star_dotProduct_gaugeFixed_mulVec`). This
file proves its coercivity in a weighted norm `‖A‖²_Γ = ∑ Γ ‖A‖²`
(`sum_mul_norm_sq_le_gaugeFixed`) from five properties, for a set `N` of gauge functions (in the
application, those with vanishing averages):

* **a slice**: every field is, up to a gauge direction of `N`, one on which the curvature and the
  averages control the weighted norm, `‖A - X λ‖²_Γ ≤ c_P (‖C (A - X λ)‖² + ∑ W ‖Q (A - X λ)‖²)`;
* **the averages see no gauge direction of `N`**: `Q X λ = 0` for `λ ∈ N`;
* **the curvature of a gauge direction is small**: `‖C X λ‖² ≤ e ‖λ‖²_{Γ₂}`;
* **`R` fixes the Laplacians of `N`**: `R Xᴴ X λ = Xᴴ X λ` for `λ ∈ N`, and every `R f` is one;
* **the solution operator is bounded**: if `λ ∈ N` and `Xᴴ X λ = R f`, then
  `‖X λ‖²_Γ ≤ c₂ ‖R f‖²` and `‖λ‖²_{Γ₂} ≤ c₃ ‖R f‖²`; if `Xᴴ X λ = R Xᴴ B`, then
  `‖X λ‖²_Γ ≤ c₁ ‖B‖²_Γ` and `‖λ‖²_{Γ₂} ≤ c₄ ‖B‖²_Γ`.

Then, if `3 c_P e c₄ ≤ 1/2`, `‖A‖²_Γ ≤ K h(A)` with
`K = 18 (1 + c₁) c_P (1 + e c₃) + 3 c₂`.

**Proof.** Remove the gauge-fixing part first: `λ₀ ∈ N` with `Xᴴ X λ₀ = R Xᴴ A` puts
`A₀ = A - X λ₀` in the Landau gauge `R Xᴴ A₀ = 0`, at a cost `‖X λ₀‖²_Γ ≤ c₂ ‖R Xᴴ A‖²`. Then pass
from `A₀` to the slice, `A₀ = A_s + X λ₁`, `λ₁ ∈ N`: the Landau gauge forces
`Xᴴ X λ₁ = R Xᴴ (-A_s)`, so `‖X λ₁‖²_Γ ≤ c₁ ‖A_s‖²_Γ`. On the slice, `Q A_s = Q A` and
`C A_s = C A - C X λ₀ - C X λ₁`, whose last two terms are small.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {V Λ P B : Type*} [Fintype V] [Fintype Λ] [Fintype P]
  [Fintype B]

omit [Fintype V] in
/-- `‖a + b + c‖² ≤ 3 (‖a‖² + ‖b‖² + ‖c‖²)` in a weighted sum of squares. -/
theorem sum_mul_norm_add_add_sq_le {I : Type*} [Fintype I] {Γ : I → ℝ} (hΓ : ∀ i, 0 ≤ Γ i)
    (a b c : I → 𝕜) :
    ∑ i, Γ i * ‖(a + b + c) i‖ ^ 2 ≤
      3 * (∑ i, Γ i * ‖a i‖ ^ 2 + ∑ i, Γ i * ‖b i‖ ^ 2 + ∑ i, Γ i * ‖c i‖ ^ 2) := by
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h : ‖a i + b i + c i‖ ≤ ‖a i‖ + ‖b i‖ + ‖c i‖ := norm_add₃_le
  have h0 : 0 ≤ ‖(a + b + c) i‖ := norm_nonneg _
  have h1 : ‖(a + b + c) i‖ ^ 2 ≤ (‖a i‖ + ‖b i‖ + ‖c i‖) ^ 2 :=
    pow_le_pow_left₀ h0 (by simpa using h) 2
  have h2 : (‖a i‖ + ‖b i‖ + ‖c i‖) ^ 2 ≤ 3 * (‖a i‖ ^ 2 + ‖b i‖ ^ 2 + ‖c i‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a i‖ - ‖b i‖), sq_nonneg (‖b i‖ - ‖c i‖),
      sq_nonneg (‖a i‖ - ‖c i‖)]
  have hΓi := hΓ i
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hΓi]

/-- **The quadratic form of the gauge-fixed operator**: for a star projection `R`,
`Re ⟨A, (Cᴴ C + X R Xᴴ + Qᴴ W Q) A⟩ = ‖C A‖² + ‖R Xᴴ A‖² + ∑ W ‖Q A‖²`. -/
theorem re_star_dotProduct_gaugeFixed_mulVec [DecidableEq B] (X : Matrix V Λ 𝕜)
    (C : Matrix P V 𝕜) (Q : Matrix B V 𝕜) (W : B → ℝ) {R : Matrix Λ Λ 𝕜} (hRh : Rᴴ = R)
    (hRR : R * R = R) (A : V → 𝕜) :
    RCLike.re (star A ⬝ᵥ ((Cᴴ * C + X * R * Xᴴ + Qᴴ * diagonal (fun b ↦ (W b : 𝕜)) * Q) *ᵥ A)) =
      ∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2 +
        ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2 := by
  have hself : ∀ (M : Matrix B V 𝕜) (w : B → 𝕜),
      star A ⬝ᵥ (Mᴴ *ᵥ w) = star (M *ᵥ A) ⬝ᵥ w := fun M w ↦ by
    rw [dotProduct_mulVec, star_mulVec]
  have hC : star A ⬝ᵥ ((Cᴴ * C) *ᵥ A) = star (C *ᵥ A) ⬝ᵥ (C *ᵥ A) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
  have hR : star A ⬝ᵥ ((X * R * Xᴴ) *ᵥ A) =
      star (R *ᵥ (Xᴴ *ᵥ A)) ⬝ᵥ (R *ᵥ (Xᴴ *ᵥ A)) := by
    have e1 : star A ⬝ᵥ ((X * R * Xᴴ) *ᵥ A) = star (Xᴴ *ᵥ A) ⬝ᵥ (R *ᵥ (Xᴴ *ᵥ A)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
        conjTranspose_conjTranspose]
    rw [e1]
    conv_lhs => rw [← hRR, ← mulVec_mulVec]
    rw [dotProduct_mulVec, star_mulVec R, hRh]
  have hQ : RCLike.re (star A ⬝ᵥ ((Qᴴ * diagonal (fun b ↦ (W b : 𝕜)) * Q) *ᵥ A)) =
      ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hself]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum, RCLike.star_def]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, map_add, map_add, hC, hR, hQ,
    re_star_dotProduct_self (C *ᵥ A), re_star_dotProduct_self (R *ᵥ (Xᴴ *ᵥ A))]

/-- **The quadratic form of the gauge-fixed operator with half the curvature form** (the operator
`Δ_a = Δ + D R D* + Q* a Q` of T. Bałaban, CMP 99 (1985), 389, (3.26), at `U = 1`, `Δ = ½ Cᴴ C`):
`Re ⟨A, (½ Cᴴ C + X R Xᴴ + Qᴴ W Q) A⟩ = ½ ‖C A‖² + ‖R Xᴴ A‖² + ∑ W ‖Q A‖²`. -/
theorem re_star_dotProduct_half_gaugeFixed_mulVec [DecidableEq B] (X : Matrix V Λ 𝕜)
    (C : Matrix P V 𝕜) (Q : Matrix B V 𝕜) (W : B → ℝ) {R : Matrix Λ Λ 𝕜} (hRh : Rᴴ = R)
    (hRR : R * R = R) (A : V → 𝕜) :
    RCLike.re (star A ⬝ᵥ ((((1 / 2 : ℝ) : 𝕜) • (Cᴴ * C) + X * R * Xᴴ +
        Qᴴ * diagonal (fun b ↦ (W b : 𝕜)) * Q) *ᵥ A)) =
      1 / 2 * ∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2 +
        ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2 := by
  have h := re_star_dotProduct_gaugeFixed_mulVec X C Q W hRh hRR A
  have hC : RCLike.re (star A ⬝ᵥ ((Cᴴ * C) *ᵥ A)) = ∑ p, ‖(C *ᵥ A) p‖ ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, re_star_dotProduct_self]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, map_add, map_add, hC] at h
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, map_add, map_add, smul_mulVec,
    dotProduct_smul, smul_eq_mul, RCLike.re_ofReal_mul, hC]
  linarith

/-- **On the constrained tangent space the gauge-fixed form is the curvature form**: if
`Q A = 0` and `R Xᴴ A = 0` (the space `K = ker Q ∩ ker (R D*)` of CMP 102 (1985), Sect. E, and of
research note RS14 (4.7)), then `Re ⟨A, (Cᴴ C + X R Xᴴ + Qᴴ W Q) A⟩ = ‖C A‖²`. Positivity of the
form of `Δ₁` on `K` is therefore the coercivity of the gauge-fixed form restricted to `K`. -/
theorem re_star_dotProduct_gaugeFixed_mulVec_of_mem [DecidableEq B] (X : Matrix V Λ 𝕜)
    (C : Matrix P V 𝕜) (Q : Matrix B V 𝕜) (W : B → ℝ) {R : Matrix Λ Λ 𝕜} (hRh : Rᴴ = R)
    (hRR : R * R = R) {A : V → 𝕜} (hQ : Q *ᵥ A = 0) (hR : R *ᵥ (Xᴴ *ᵥ A) = 0) :
    RCLike.re (star A ⬝ᵥ ((Cᴴ * C + X * R * Xᴴ + Qᴴ * diagonal (fun b ↦ (W b : 𝕜)) * Q) *ᵥ A)) =
      ∑ p, ‖(C *ᵥ A) p‖ ^ 2 := by
  rw [re_star_dotProduct_gaugeFixed_mulVec X C Q W hRh hRR A, hQ, hR]
  simp

/-- **Coercivity of the gauge-fixed form from a gauge slice**: under the hypotheses of the module
docstring, `‖A‖²_Γ ≤ K (‖C A‖² + ‖R Xᴴ A‖² + ∑ W ‖Q A‖²)`,
`K = 18 (1 + c₁) c_P (1 + e c₃) + 3 c₂`, if `3 c_P e c₄ ≤ 1/2`. -/
theorem sum_mul_norm_sq_le_gaugeFixed (X : Matrix V Λ 𝕜) (C : Matrix P V 𝕜) (Q : Matrix B V 𝕜)
    (R : Matrix Λ Λ 𝕜) (hRR : R * R = R) (W : B → ℝ) (hW : ∀ b, 0 ≤ W b) (Γ : V → ℝ)
    (hΓ : ∀ v, 0 ≤ Γ v) (Γ₂ : Λ → ℝ) (N : Set (Λ → 𝕜)) {c₁ c₂ c₃ c₄ cP e : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hcP : 0 ≤ cP) (he : 0 ≤ e)
    (hRN : ∀ μ ∈ N, R *ᵥ (Xᴴ *ᵥ (X *ᵥ μ)) = Xᴴ *ᵥ (X *ᵥ μ))
    (hsol : ∀ f, ∃ μ ∈ N, Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ f)
    (hT₀ : ∀ μ ∈ N, ∀ f, Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ f →
      ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2 ≤ c₂ * ∑ x, ‖(R *ᵥ f) x‖ ^ 2 ∧
        ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ c₃ * ∑ x, ‖(R *ᵥ f) x‖ ^ 2)
    (hT₁ : ∀ μ ∈ N, ∀ A', Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ (Xᴴ *ᵥ A') →
      ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2 ≤ c₁ * ∑ v, Γ v * ‖A' v‖ ^ 2 ∧
        ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ c₄ * ∑ v, Γ v * ‖A' v‖ ^ 2)
    (hQX : ∀ μ ∈ N, Q *ᵥ (X *ᵥ μ) = 0)
    (hCX : ∀ μ, ∑ p, ‖(C *ᵥ (X *ᵥ μ)) p‖ ^ 2 ≤ e * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hP : ∀ A', ∃ μ ∈ N, ∑ v, Γ v * ‖(A' - X *ᵥ μ) v‖ ^ 2 ≤
      cP * (∑ p, ‖(C *ᵥ (A' - X *ᵥ μ)) p‖ ^ 2 + ∑ b, W b * ‖(Q *ᵥ (A' - X *ᵥ μ)) b‖ ^ 2))
    (hsmall : 3 * cP * e * c₄ ≤ 1 / 2) (A : V → 𝕜) :
    ∑ v, Γ v * ‖A v‖ ^ 2 ≤ (18 * (1 + c₁) * cP * (1 + e * c₃) + 3 * c₂) *
      (∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2 +
        ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2) := by
  set g := ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2
  set cA := ∑ p, ‖(C *ᵥ A) p‖ ^ 2
  set qA := ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2
  have hg : 0 ≤ g := sum_nonneg fun _ _ ↦ by positivity
  have hcA : 0 ≤ cA := sum_nonneg fun _ _ ↦ by positivity
  have hqA : 0 ≤ qA := sum_nonneg fun b _ ↦ mul_nonneg (hW b) (by positivity)
  -- the Landau gauge
  obtain ⟨μ₀, hμ₀N, hμ₀⟩ := hsol (Xᴴ *ᵥ A)
  obtain ⟨hX₀, hμ₀Γ⟩ := hT₀ μ₀ hμ₀N _ hμ₀
  set A₀ := A - X *ᵥ μ₀
  have hA₀ : R *ᵥ (Xᴴ *ᵥ A₀) = 0 := by
    rw [mulVec_sub, mulVec_sub, hμ₀, mulVec_mulVec (Xᴴ *ᵥ A) R R, hRR, sub_self]
  -- the slice
  obtain ⟨μ₁, hμ₁N, hPμ₁⟩ := hP A₀
  set As := A₀ - X *ᵥ μ₁
  have hμ₁ : Xᴴ *ᵥ (X *ᵥ μ₁) = R *ᵥ (Xᴴ *ᵥ (-As)) := by
    have e1 : R *ᵥ (Xᴴ *ᵥ (X *ᵥ μ₁)) = R *ᵥ (Xᴴ *ᵥ A₀) - R *ᵥ (Xᴴ *ᵥ As) := by
      simp only [As, mulVec_sub]
      abel
    rw [← hRN μ₁ hμ₁N, e1, hA₀, zero_sub, mulVec_neg, mulVec_neg]
  obtain ⟨hX₁, hμ₁Γ⟩ := hT₁ μ₁ hμ₁N _ hμ₁
  have hneg : ∑ v, Γ v * ‖(-As) v‖ ^ 2 = ∑ v, Γ v * ‖As v‖ ^ 2 := by simp
  rw [hneg] at hX₁ hμ₁Γ
  set s := ∑ v, Γ v * ‖As v‖ ^ 2
  have hs : 0 ≤ s := sum_nonneg fun v _ ↦ mul_nonneg (hΓ v) (by positivity)
  -- the averages and the curvature on the slice
  have hQs : Q *ᵥ As = Q *ᵥ A := by
    simp only [As, A₀, mulVec_sub, hQX μ₀ hμ₀N, hQX μ₁ hμ₁N, sub_zero]
  have hCs : ∑ p, ‖(C *ᵥ As) p‖ ^ 2 ≤ 3 * (cA + e * (c₃ * g) + e * (c₄ * s)) := by
    have e1 : C *ᵥ As = C *ᵥ A + -(C *ᵥ (X *ᵥ μ₀)) + -(C *ᵥ (X *ᵥ μ₁)) := by
      simp only [As, A₀, mulVec_sub]
      abel
    have h3 := sum_mul_norm_add_add_sq_le (Γ := fun _ : P ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (C *ᵥ A) (-(C *ᵥ (X *ᵥ μ₀))) (-(C *ᵥ (X *ᵥ μ₁)))
    simp only [Pi.neg_apply, norm_neg, one_mul] at h3
    rw [e1]
    refine h3.trans ?_
    have h1 := hCX μ₀
    have h2 := hCX μ₁
    gcongr
    · exact h1.trans (mul_le_mul_of_nonneg_left hμ₀Γ he)
    · exact h2.trans (mul_le_mul_of_nonneg_left hμ₁Γ he)
  have hsl : s ≤ cP * (3 * (cA + e * (c₃ * g) + e * (c₄ * s)) + qA) := by
    refine hPμ₁.trans (mul_le_mul_of_nonneg_left ?_ hcP)
    rw [hQs]
    linarith
  have hs2 : s ≤ 2 * cP * (3 * cA + 3 * e * c₃ * g + qA) := by nlinarith
  -- reassembling `A = As + X μ₁ + X μ₀`
  have hA : A = As + X *ᵥ μ₁ + X *ᵥ μ₀ := by simp only [As, A₀]; abel
  have htot := sum_mul_norm_add_add_sq_le hΓ As (X *ᵥ μ₁) (X *ᵥ μ₀)
  rw [← hA] at htot
  calc ∑ v, Γ v * ‖A v‖ ^ 2 ≤ 3 * (s + c₁ * s + c₂ * g) := by
        refine htot.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        linarith
    _ = 3 * (1 + c₁) * s + 3 * c₂ * g := by ring
    _ ≤ 3 * (1 + c₁) * (2 * cP * (3 * cA + 3 * e * c₃ * g + qA)) + 3 * c₂ * g := by
        gcongr
    _ ≤ (18 * (1 + c₁) * cP * (1 + e * c₃) + 3 * c₂) * (cA + g + qA) := by
        have h1 : 0 ≤ (1 + c₁) * cP := by positivity
        have h2 : 0 ≤ (1 + c₁) * cP * (e * c₃) := by positivity
        nlinarith [mul_nonneg h1 hcA, mul_nonneg h1 hqA, mul_nonneg h2 hcA, mul_nonneg h2 hqA,
          mul_nonneg h1 hg, mul_nonneg h2 hg, mul_nonneg hc₂ hcA, mul_nonneg hc₂ hqA]

/-- **Coercivity of the gauge-fixed form with an intertwining defect**: the statement of
`sum_mul_norm_sq_le_gaugeFixed` when the averages see the gauge directions of `N` only up to a
defect, `∑ W ‖Q X λ‖² ≤ e' ‖λ‖²_{Γ₂}` for `λ ∈ N` (the curvature defect of the covariant averages
at `U ≠ 1`): if `3 c_P (e + e') c₄ ≤ 1/2`, then `‖A‖²_Γ ≤ K (‖C A‖² + ‖R Xᴴ A‖² + ∑ W ‖Q A‖²)`,
`K = 18 (1 + c₁) c_P (1 + (e + e') c₃) + 3 c₂`. -/
theorem sum_mul_norm_sq_le_gaugeFixed_of_defect (X : Matrix V Λ 𝕜) (C : Matrix P V 𝕜)
    (Q : Matrix B V 𝕜) (R : Matrix Λ Λ 𝕜) (hRR : R * R = R) (W : B → ℝ) (hW : ∀ b, 0 ≤ W b)
    (Γ : V → ℝ) (hΓ : ∀ v, 0 ≤ Γ v) (Γ₂ : Λ → ℝ) (N : Set (Λ → 𝕜)) {c₁ c₂ c₃ c₄ cP e e' : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hcP : 0 ≤ cP) (he : 0 ≤ e) (he' : 0 ≤ e')
    (hRN : ∀ μ ∈ N, R *ᵥ (Xᴴ *ᵥ (X *ᵥ μ)) = Xᴴ *ᵥ (X *ᵥ μ))
    (hsol : ∀ f, ∃ μ ∈ N, Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ f)
    (hT₀ : ∀ μ ∈ N, ∀ f, Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ f →
      ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2 ≤ c₂ * ∑ x, ‖(R *ᵥ f) x‖ ^ 2 ∧
        ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ c₃ * ∑ x, ‖(R *ᵥ f) x‖ ^ 2)
    (hT₁ : ∀ μ ∈ N, ∀ A', Xᴴ *ᵥ (X *ᵥ μ) = R *ᵥ (Xᴴ *ᵥ A') →
      ∑ v, Γ v * ‖(X *ᵥ μ) v‖ ^ 2 ≤ c₁ * ∑ v, Γ v * ‖A' v‖ ^ 2 ∧
        ∑ x, Γ₂ x * ‖μ x‖ ^ 2 ≤ c₄ * ∑ v, Γ v * ‖A' v‖ ^ 2)
    (hQX : ∀ μ ∈ N, ∑ b, W b * ‖(Q *ᵥ (X *ᵥ μ)) b‖ ^ 2 ≤ e' * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hCX : ∀ μ, ∑ p, ‖(C *ᵥ (X *ᵥ μ)) p‖ ^ 2 ≤ e * ∑ x, Γ₂ x * ‖μ x‖ ^ 2)
    (hP : ∀ A', ∃ μ ∈ N, ∑ v, Γ v * ‖(A' - X *ᵥ μ) v‖ ^ 2 ≤
      cP * (∑ p, ‖(C *ᵥ (A' - X *ᵥ μ)) p‖ ^ 2 + ∑ b, W b * ‖(Q *ᵥ (A' - X *ᵥ μ)) b‖ ^ 2))
    (hsmall : 3 * cP * (e + e') * c₄ ≤ 1 / 2) (A : V → 𝕜) :
    ∑ v, Γ v * ‖A v‖ ^ 2 ≤ (18 * (1 + c₁) * cP * (1 + (e + e') * c₃) + 3 * c₂) *
      (∑ p, ‖(C *ᵥ A) p‖ ^ 2 + ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2 +
        ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2) := by
  set g := ∑ x, ‖(R *ᵥ (Xᴴ *ᵥ A)) x‖ ^ 2
  set cA := ∑ p, ‖(C *ᵥ A) p‖ ^ 2
  set qA := ∑ b, W b * ‖(Q *ᵥ A) b‖ ^ 2
  have hg : 0 ≤ g := sum_nonneg fun _ _ ↦ by positivity
  have hcA : 0 ≤ cA := sum_nonneg fun _ _ ↦ by positivity
  have hqA : 0 ≤ qA := sum_nonneg fun b _ ↦ mul_nonneg (hW b) (by positivity)
  obtain ⟨μ₀, hμ₀N, hμ₀⟩ := hsol (Xᴴ *ᵥ A)
  obtain ⟨hX₀, hμ₀Γ⟩ := hT₀ μ₀ hμ₀N _ hμ₀
  set A₀ := A - X *ᵥ μ₀
  have hA₀ : R *ᵥ (Xᴴ *ᵥ A₀) = 0 := by
    rw [mulVec_sub, mulVec_sub, hμ₀, mulVec_mulVec (Xᴴ *ᵥ A) R R, hRR, sub_self]
  obtain ⟨μ₁, hμ₁N, hPμ₁⟩ := hP A₀
  set As := A₀ - X *ᵥ μ₁
  have hμ₁ : Xᴴ *ᵥ (X *ᵥ μ₁) = R *ᵥ (Xᴴ *ᵥ (-As)) := by
    have e1 : R *ᵥ (Xᴴ *ᵥ (X *ᵥ μ₁)) = R *ᵥ (Xᴴ *ᵥ A₀) - R *ᵥ (Xᴴ *ᵥ As) := by
      simp only [As, mulVec_sub]
      abel
    rw [← hRN μ₁ hμ₁N, e1, hA₀, zero_sub, mulVec_neg, mulVec_neg]
  obtain ⟨hX₁, hμ₁Γ⟩ := hT₁ μ₁ hμ₁N _ hμ₁
  have hneg : ∑ v, Γ v * ‖(-As) v‖ ^ 2 = ∑ v, Γ v * ‖As v‖ ^ 2 := by simp
  rw [hneg] at hX₁ hμ₁Γ
  set s := ∑ v, Γ v * ‖As v‖ ^ 2
  have hs : 0 ≤ s := sum_nonneg fun v _ ↦ mul_nonneg (hΓ v) (by positivity)
  have hQs : ∑ b, W b * ‖(Q *ᵥ As) b‖ ^ 2 ≤ 3 * (qA + e' * (c₃ * g) + e' * (c₄ * s)) := by
    have e1 : Q *ᵥ As = Q *ᵥ A + -(Q *ᵥ (X *ᵥ μ₀)) + -(Q *ᵥ (X *ᵥ μ₁)) := by
      simp only [As, A₀, mulVec_sub]
      abel
    have h3 := sum_mul_norm_add_add_sq_le hW (Q *ᵥ A) (-(Q *ᵥ (X *ᵥ μ₀)))
      (-(Q *ᵥ (X *ᵥ μ₁)))
    simp only [Pi.neg_apply, norm_neg] at h3
    rw [e1]
    refine h3.trans ?_
    gcongr
    · exact (hQX μ₀ hμ₀N).trans (mul_le_mul_of_nonneg_left hμ₀Γ he')
    · exact (hQX μ₁ hμ₁N).trans (mul_le_mul_of_nonneg_left hμ₁Γ he')
  have hCs : ∑ p, ‖(C *ᵥ As) p‖ ^ 2 ≤ 3 * (cA + e * (c₃ * g) + e * (c₄ * s)) := by
    have e1 : C *ᵥ As = C *ᵥ A + -(C *ᵥ (X *ᵥ μ₀)) + -(C *ᵥ (X *ᵥ μ₁)) := by
      simp only [As, A₀, mulVec_sub]
      abel
    have h3 := sum_mul_norm_add_add_sq_le (Γ := fun _ : P ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      (C *ᵥ A) (-(C *ᵥ (X *ᵥ μ₀))) (-(C *ᵥ (X *ᵥ μ₁)))
    simp only [Pi.neg_apply, norm_neg, one_mul] at h3
    rw [e1]
    refine h3.trans ?_
    gcongr
    · exact (hCX μ₀).trans (mul_le_mul_of_nonneg_left hμ₀Γ he)
    · exact (hCX μ₁).trans (mul_le_mul_of_nonneg_left hμ₁Γ he)
  have hsl : s ≤ cP * (3 * (cA + e * (c₃ * g) + e * (c₄ * s)) +
      3 * (qA + e' * (c₃ * g) + e' * (c₄ * s))) :=
    hPμ₁.trans (mul_le_mul_of_nonneg_left (add_le_add hCs hQs) hcP)
  have hs2 : s ≤ 2 * cP * (3 * cA + 3 * qA + 3 * (e + e') * c₃ * g) := by nlinarith
  have hA : A = As + X *ᵥ μ₁ + X *ᵥ μ₀ := by simp only [As, A₀]; abel
  have htot := sum_mul_norm_add_add_sq_le hΓ As (X *ᵥ μ₁) (X *ᵥ μ₀)
  rw [← hA] at htot
  calc ∑ v, Γ v * ‖A v‖ ^ 2 ≤ 3 * (s + c₁ * s + c₂ * g) := by
        refine htot.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        linarith
    _ = 3 * (1 + c₁) * s + 3 * c₂ * g := by ring
    _ ≤ 3 * (1 + c₁) * (2 * cP * (3 * cA + 3 * qA + 3 * (e + e') * c₃ * g)) + 3 * c₂ * g := by
        gcongr
    _ ≤ (18 * (1 + c₁) * cP * (1 + (e + e') * c₃) + 3 * c₂) * (cA + g + qA) := by
        have h1 : 0 ≤ (1 + c₁) * cP := by positivity
        have h2 : 0 ≤ (1 + c₁) * cP * ((e + e') * c₃) := by positivity
        nlinarith [mul_nonneg h1 hcA, mul_nonneg h1 hqA, mul_nonneg h2 hcA, mul_nonneg h2 hqA,
          mul_nonneg h1 hg, mul_nonneg h2 hg, mul_nonneg hc₂ hcA, mul_nonneg hc₂ hqA]

end Matrix
