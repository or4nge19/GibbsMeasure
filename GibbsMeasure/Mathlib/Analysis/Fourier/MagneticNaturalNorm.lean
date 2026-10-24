/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticRegulator

/-!
# Two-sided weighted bounds in the truncated magnetic symbol calculus

[CA] §10.6 (Definition of admissible infrared families) measures a matrix symbol `v` in the
natural norm `‖J⁻¹ v J⁻¹‖`, with the matrix weight `J = (1 + H⁽⁰⁾)^{1/2}`. A scalar weight `w` is
the case `J = w^{1/2}`; a fibre carrying a non-scalar `H⁽⁰⁾` (the coarse Bloch–Floquet picture)
needs the matrix weight. This file owns the bounds of the truncated magnetic symbol calculus for
two-sided multipliers `l Y r`, and the regulator-change lemma in the natural norm; the scalar
statements are its corollaries.

## Main results

* `SandwichBound l r N C Y`: `‖l Y r‖ ≤ C` for `Y` and its partial derivatives of order at most
  `N`; stable under sums and scalars, and under products with a pairing `m m' = 1`
  (`SandwichBound.mul`, through `l Y Z r = (l Y m) (m' Z r)`), hence under the bidifferential
  operators (`SandwichBound.bidiff₁`, `SandwichBound.bidiff₂`).
* `Jet.SandwichBounded`, `Jet.SandwichBounded.star`, `Jet.SandwichBounded.starInv`: jets bounded
  between multipliers are stable under `⋆` and `⋆`-inversion, with the constants `starConst` and
  `invConst` of the scalar calculus, depending only on `d` (not on the fibre dimension).
* `derivBound_iff_sandwichBound`, `Jet.bounded_iff_sandwichBounded`: the scalar bound `C w^k` is
  the two-sided bound with `l = r = w^{-k/2}`.
* `Matrix.norm_mul_ringInverse_mul_le_of_mul_re_dotProduct_le`: if `γ ‖J v‖² ≤ re ⟨v, A v⟩`,
  `γ > 0`, `J` Hermitian, then `‖J A⁻¹ J‖ ≤ γ⁻¹`; `J = 1` is
  `Matrix.norm_ringInverse_le_of_mul_re_dotProduct_le`.
* `IsNatAdmissible`: [CA] Definition (admissible infrared families) (a1)–(a3) in the natural
  norm; **`norm_regulatedTrace_sub_le_nat`: the regulator-change lemma**
  `|τ[W₁] - τ[W₀]| ≤ C_local h F²`, `C_local = regulatorConst d γ C_v C₁ C_H`, uniformly in the
  fibre dimension and in `J`; `norm_regulatedTrace_sub_le_of_isNatAdmissible` (different
  constants); **`norm_add_sum_regulatedTrace_le_nat`: the comparison remainder `C_cmp` of the
  one-loop drift** ([CA] (one-loop-drift-3)): from the bare-trace identity, the admissibility of
  both regulators and the block-mass bound `C_S`,
  `|X + ∑_q τ_q[W̄_q]| ≤ |sectors| (C_reg + C_S) h F²`.
* `IsAdmissible.isNatAdmissible`: admissibility with the weight `w` is natural admissibility with
  `J = w^{1/2}`, with the same constants. Hence `norm_regulatedTrace_sub_le`,
  `norm_regulatedTrace_sub_le_of_isAdmissible` and `norm_add_sum_regulatedTrace_le` for the
  scalar weight.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition (admissible infrared families) and
  Lemma (regulator change) with its proof.
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped ContDiff

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Two-sided bounds on partial derivatives -/

section Sandwich

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `SandwichBound l r N C Y`: the function `Y` and its iterated partial derivatives of order at
most `N` are bounded by `C` between the multipliers `l` and `r`: `‖l Y r‖ ≤ C` pointwise. -/
def SandwichBound (l r : (ι → ℝ) → A) : ℕ → ℝ → ((ι → ℝ) → A) → Prop
  | 0, C, Y => ∀ κ, ‖l κ * Y κ * r κ‖ ≤ C
  | N + 1, C, Y => (∀ κ, ‖l κ * Y κ * r κ‖ ≤ C) ∧ ∀ a, SandwichBound l r N C (pderiv a Y)

variable {l m m' r : (ι → ℝ) → A} {N : ℕ} {C C' D : ℝ} {Y Z : (ι → ℝ) → A}

omit [Fintype ι] in
theorem SandwichBound.le (h : SandwichBound l r N C Y) (κ : ι → ℝ) :
    ‖l κ * Y κ * r κ‖ ≤ C := by
  cases N with
  | zero => exact h κ
  | succ N => exact h.1 κ

omit [Fintype ι] in
theorem SandwichBound.partial (h : SandwichBound l r (N + 1) C Y) (a : ι) :
    SandwichBound l r N C (pderiv a Y) :=
  h.2 a

omit [Fintype ι] in
theorem SandwichBound.of_succ (h : SandwichBound l r (N + 1) C Y) : SandwichBound l r N C Y := by
  induction N generalizing Y with
  | zero => exact h.1
  | succ N ih => exact ⟨h.1, fun a ↦ ih (h.2 a)⟩

omit [Fintype ι] in
theorem SandwichBound.of_le {M : ℕ} (h : SandwichBound l r N C Y) (hMN : M ≤ N) :
    SandwichBound l r M C Y := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := by omega
    exact h
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le hMN with hlt | rfl
    · exact ih h.of_succ (by omega)
    · exact h

omit [Fintype ι] in
theorem SandwichBound.nonneg (h : SandwichBound l r N C Y) : 0 ≤ C :=
  (norm_nonneg _).trans (h.le 0)

omit [Fintype ι] in
theorem SandwichBound.mono (h : SandwichBound l r N C Y) (hC : C ≤ C') :
    SandwichBound l r N C' Y := by
  induction N generalizing Y with
  | zero => exact fun κ ↦ (h κ).trans hC
  | succ N ih => exact ⟨fun κ ↦ (h.1 κ).trans hC, fun a ↦ ih (h.2 a)⟩

theorem SandwichBound.add (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (h₁ : SandwichBound l r N C Y) (h₂ : SandwichBound l r N D Z) :
    SandwichBound l r N (C + D) fun κ ↦ Y κ + Z κ := by
  have base (U V : (ι → ℝ) → A) (κ : ι → ℝ) (h₁' : ‖l κ * U κ * r κ‖ ≤ C)
      (h₂' : ‖l κ * V κ * r κ‖ ≤ D) : ‖l κ * (U κ + V κ) * r κ‖ ≤ C + D := by
    rw [mul_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₁' h₂')
  induction N generalizing Y Z with
  | zero => exact fun κ ↦ base Y Z κ (h₁ κ) (h₂ κ)
  | succ N ih =>
    refine ⟨fun κ ↦ base Y Z κ (h₁.1 κ) (h₂.1 κ), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ Y κ + Z κ) = fun κ ↦ pderiv a Y κ + pderiv a Z κ :=
      funext fun κ ↦ pderiv_add (differentiableAt_of_contDiff hY κ)
        (differentiableAt_of_contDiff hZ κ) a
    rw [e]
    exact ih (contDiff_pderiv hY a) (contDiff_pderiv hZ a) (h₁.2 a) (h₂.2 a)

theorem SandwichBound.neg (hY : ContDiff ℝ ∞ Y) (h : SandwichBound l r N C Y) :
    SandwichBound l r N C fun κ ↦ -Y κ := by
  have base (U : (ι → ℝ) → A) (κ : ι → ℝ) : ‖l κ * -U κ * r κ‖ = ‖l κ * U κ * r κ‖ := by
    rw [mul_neg, neg_mul, norm_neg]
  induction N generalizing Y with
  | zero => exact fun κ ↦ (base Y κ).trans_le (h κ)
  | succ N ih =>
    refine ⟨fun κ ↦ (base Y κ).trans_le (h.1 κ), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ -Y κ) = fun κ ↦ -pderiv a Y κ :=
      funext fun κ ↦ pderiv_neg (differentiableAt_of_contDiff hY κ) a
    rw [e]
    exact ih (contDiff_pderiv hY a) (h.2 a)

theorem SandwichBound.smul (hY : ContDiff ℝ ∞ Y) (h : SandwichBound l r N C Y) (c : ℂ) :
    SandwichBound l r N (‖c‖ * C) fun κ ↦ c • Y κ := by
  have base (U : (ι → ℝ) → A) (κ : ι → ℝ) (h' : ‖l κ * U κ * r κ‖ ≤ C) :
      ‖l κ * (c • U κ) * r κ‖ ≤ ‖c‖ * C := by
    rw [mul_smul_comm, smul_mul_assoc]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h' (norm_nonneg c))
  induction N generalizing Y with
  | zero => exact fun κ ↦ base Y κ (h κ)
  | succ N ih =>
    refine ⟨fun κ ↦ base Y κ (h.1 κ), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ c • Y κ) = fun κ ↦ c • pderiv a Y κ :=
      funext fun κ ↦ pderiv_const_smul (differentiableAt_of_contDiff hY κ) c a
    rw [e]
    exact ih (contDiff_pderiv hY a) (h.2 a)

theorem SandwichBound.sum {β : Type*} (s : Finset β) {Y : β → (ι → ℝ) → A} {C : β → ℝ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i)) (h : ∀ i ∈ s, SandwichBound l r N (C i) (Y i)) :
    SandwichBound l r N (∑ i ∈ s, C i) fun κ ↦ ∑ i ∈ s, Y i κ := by
  have base (U : β → (ι → ℝ) → A) (κ : ι → ℝ) (h' : ∀ i ∈ s, ‖l κ * U i κ * r κ‖ ≤ C i) :
      ‖l κ * (∑ i ∈ s, U i κ) * r κ‖ ≤ ∑ i ∈ s, C i := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum h')
  induction N generalizing Y with
  | zero => exact fun κ ↦ base Y κ fun i hi ↦ h i hi κ
  | succ N ih =>
    refine ⟨fun κ ↦ base Y κ fun i hi ↦ (h i hi).1 κ, fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ ∑ i ∈ s, Y i κ) = fun κ ↦ ∑ i ∈ s, pderiv a (Y i) κ :=
      funext fun κ ↦ pderiv_sum s (fun i hi ↦ differentiableAt_of_contDiff (hY i hi) κ) a
    rw [e]
    exact ih (fun i hi ↦ contDiff_pderiv (hY i hi) a) fun i hi ↦ (h i hi).2 a

/-- **The Leibniz rule for two-sided bounds**: for a pairing `m m' = 1`,
`l (Y Z) r = (l Y m) (m' Z r)`, so constants multiply, with a binomial factor `2^N`. -/
theorem SandwichBound.mul (hm : ∀ κ, m κ * m' κ = 1) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (h₁ : SandwichBound l m N C Y) (h₂ : SandwichBound m' r N D Z) :
    SandwichBound l r N (2 ^ N * (C * D)) fun κ ↦ Y κ * Z κ := by
  have base (U V : (ι → ℝ) → A) (κ : ι → ℝ) (h₁' : ‖l κ * U κ * m κ‖ ≤ C)
      (h₂' : ‖m' κ * V κ * r κ‖ ≤ D) : ‖l κ * (U κ * V κ) * r κ‖ ≤ C * D := by
    have e : l κ * (U κ * V κ) * r κ = (l κ * U κ * m κ) * (m' κ * V κ * r κ) := by
      calc l κ * (U κ * V κ) * r κ = l κ * U κ * (m κ * m' κ) * V κ * r κ := by
            rw [hm κ, mul_one]
            simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul h₁' h₂' (norm_nonneg _) ((norm_nonneg _).trans h₁'))
  have hCD : 0 ≤ C * D := mul_nonneg h₁.nonneg h₂.nonneg
  induction N generalizing Y Z with
  | zero => exact fun κ ↦ (base Y Z κ (h₁ κ) (h₂ κ)).trans_eq (by rw [pow_zero, one_mul])
  | succ N ih =>
    refine ⟨fun κ ↦ (base Y Z κ (h₁.1 κ) (h₂.1 κ)).trans
      (le_mul_of_one_le_left hCD (one_le_pow₀ (by norm_num))), fun a ↦ ?_⟩
    have e : pderiv a (fun κ ↦ Y κ * Z κ) = fun κ ↦ pderiv a Y κ * Z κ + Y κ * pderiv a Z κ :=
      funext fun κ ↦ pderiv_mul (differentiableAt_of_contDiff hY κ)
        (differentiableAt_of_contDiff hZ κ) a
    rw [e, pow_succ, mul_two, add_mul]
    exact SandwichBound.add (by fun_prop) (by fun_prop)
      (ih (contDiff_pderiv hY a) hZ (h₁.2 a) h₂.of_succ)
      (ih hY (contDiff_pderiv hZ a) h₁.of_succ (h₂.2 a))

omit [DecidableEq ι] in
theorem sum_sum_norm_le {θ : ι → ι → ℝ} {F : ℝ} (hθ : ∀ a b, |θ a b| ≤ F) {X : ℝ}
    (hX : 0 ≤ X) : ∑ a, ∑ b, ‖(θ a b : ℂ)‖ * X ≤ (Fintype.card ι : ℝ) ^ 2 * F * X := by
  calc ∑ a, ∑ b, ‖(θ a b : ℂ)‖ * X ≤ ∑ _a : ι, ∑ _b : ι, F * X :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hθ a b) hX
    _ = (Fintype.card ι : ℝ) ^ 2 * F * X := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

omit [DecidableEq ι] in
theorem sum_sum_sum_sum_norm_le {θ : ι → ι → ℝ} {F : ℝ} (hθ : ∀ a b, |θ a b| ≤ F) {X : ℝ}
    (hX : 0 ≤ X) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖((θ a b * θ c d : ℝ) : ℂ)‖ * X ≤
      (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * X := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ‖((θ a b * θ c d : ℝ) : ℂ)‖ * X ≤
        ∑ _a : ι, ∑ _b : ι, ∑ _c : ι, ∑ _d : ι, F ^ 2 * X :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
          Finset.sum_le_sum fun d _ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _)
            ((abs_nonneg _).trans (hθ a b))) hX
    _ = (Fintype.card ι : ℝ) ^ 4 * F ^ 2 * X := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Two-sided bounds on `B₁(f, g)` from bounds on one more derivative of `f` and `g`, for a
pairing `m m' = 1`. -/
theorem SandwichBound.bidiff₁ {θ : ι → ι → ℝ} {F : ℝ} (hθ : ∀ a b, |θ a b| ≤ F)
    (hm : ∀ κ, m κ * m' κ = 1) {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h₁ : SandwichBound l m (N + 1) C f)
    (h₂ : SandwichBound m' r (N + 1) D g) :
    SandwichBound l r N ((Fintype.card ι : ℝ) ^ 2 * F * (2 ^ N * (C * D))) (bidiff₁ θ f g) := by
  have hX : 0 ≤ 2 ^ N * (C * D) := mul_nonneg (by positivity) (mul_nonneg h₁.nonneg h₂.nonneg)
  have e : MagneticSymbol.bidiff₁ θ f g =
      fun κ ↦ -(I • ∑ a, ∑ b, (θ a b : ℂ) • (pderiv a f κ * pderiv b g κ)) := rfl
  rw [e]
  refine ((SandwichBound.smul (by fun_prop) (SandwichBound.sum _ (fun a _ ↦ by fun_prop)
    fun a _ ↦ SandwichBound.sum _ (fun b _ ↦ by fun_prop) fun b _ ↦
      (SandwichBound.mul hm (contDiff_pderiv hf a) (contDiff_pderiv hg b) (h₁.partial a)
        (h₂.partial b)).smul (by fun_prop) (θ a b : ℂ)) I).neg (by fun_prop)).mono ?_
  rw [norm_I, one_mul]
  exact sum_sum_norm_le hθ hX

/-- Two-sided bounds on `B₂(f, g)` from bounds on two more derivatives of `f` and `g`, for a
pairing `m m' = 1`. -/
theorem SandwichBound.bidiff₂ {θ : ι → ι → ℝ} {F : ℝ} (hθ : ∀ a b, |θ a b| ≤ F)
    (hm : ∀ κ, m κ * m' κ = 1) {f g : (ι → ℝ) → A} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h₁ : SandwichBound l m (N + 2) C f)
    (h₂ : SandwichBound m' r (N + 2) D g) :
    SandwichBound l r N ((Fintype.card ι : ℝ) ^ 4 * F ^ 2 * (2 ^ N * (C * D)))
      (bidiff₂ θ f g) := by
  have hX : 0 ≤ 2 ^ N * (C * D) := mul_nonneg (by positivity) (mul_nonneg h₁.nonneg h₂.nonneg)
  have e : MagneticSymbol.bidiff₂ θ f g =
      fun κ ↦ -((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) •
        (pderiv c (pderiv a f) κ * pderiv d (pderiv b g) κ)) := rfl
  rw [e]
  refine ((SandwichBound.smul (by fun_prop) (SandwichBound.sum _ (fun a _ ↦ by fun_prop)
    fun a _ ↦ SandwichBound.sum _ (fun b _ ↦ by fun_prop) fun b _ ↦
      SandwichBound.sum _ (fun c _ ↦ by fun_prop) fun c _ ↦
      SandwichBound.sum _ (fun d _ ↦ by fun_prop) fun d _ ↦
      (SandwichBound.mul hm (contDiff_pderiv (contDiff_pderiv hf a) c)
        (contDiff_pderiv (contDiff_pderiv hg b) d) ((h₁.partial a).partial c)
        ((h₂.partial b).partial d)).smul (by fun_prop) ((θ a b * θ c d : ℝ) : ℂ))
      (1 / 2 : ℂ)).neg (by fun_prop)).mono ?_
  have h2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  calc ‖(1 / 2 : ℂ)‖ * ∑ a, ∑ b, ∑ c, ∑ d, ‖((θ a b * θ c d : ℝ) : ℂ)‖ * (2 ^ N * (C * D))
      ≤ 1 * ((Fintype.card ι : ℝ) ^ 4 * F ^ 2 * (2 ^ N * (C * D))) :=
        mul_le_mul h2 (sum_sum_sum_sum_norm_le hθ hX)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) hX) zero_le_one
    _ = _ := one_mul _

end Sandwich

/-! ### Jets bounded between multipliers -/

section JetSandwich

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {θ : ι → ι → ℝ} {F C D : ℝ}
  {l m m' r : (ι → ℝ) → A}

/-- A jet is **bounded between `l` and `r` with constant `C`** at field strength `F`: its
coefficient of degree `j` and the partial derivatives of that coefficient of order at most
`2 - j` are bounded by `C F^j` between `l` and `r`. -/
def Jet.SandwichBounded (l r : (ι → ℝ) → A) (F C : ℝ) (t : Jet ι A) : Prop :=
  SandwichBound l r 2 C t.c₀ ∧ SandwichBound l r 1 (C * F) t.c₁ ∧
    SandwichBound l r 0 (C * F ^ 2) t.c₂

/-- **Jets bounded between multipliers are closed under the truncated product**: for a pairing
`m m' = 1`, a jet bounded between `l` and `m` times one bounded between `m'` and `r` is bounded
between `l` and `r`; constants multiply, up to `starConst d`. -/
theorem Jet.SandwichBounded.star (hm : ∀ κ, m κ * m' κ = 1) (hF : 0 ≤ F)
    (hθ : ∀ a b, |θ a b| ≤ F) {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth)
    (h₁ : t.SandwichBounded l m F C) (h₂ : s.SandwichBounded m' r F D) :
    (star θ t s).SandwichBounded l r F (starConst (Fintype.card ι) * (C * D)) := by
  obtain ⟨ht₀, ht₁, ht₂⟩ := ht
  obtain ⟨hs₀, hs₁, hs₂⟩ := hs
  obtain ⟨b₀, b₁, b₂⟩ := h₁
  obtain ⟨e₀, e₁, e₂⟩ := h₂
  have hCD : 0 ≤ C * D := mul_nonneg b₀.nonneg e₀.nonneg
  set d := (Fintype.card ι : ℝ)
  have hK : starConst d = (2 + d ^ 2) ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine (SandwichBound.mul hm ht₀ hs₀ b₀ e₀).mono ?_
    rw [hK]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) hCD
  · rw [star_c₁_eq]
    refine (SandwichBound.add (by fun_prop) (contDiff_bidiff₁ ht₀ hs₀)
      (SandwichBound.add (by fun_prop) (by fun_prop)
        (SandwichBound.mul hm ht₀ hs₁ b₀.of_succ e₁)
        (SandwichBound.mul hm ht₁ hs₀ b₁ e₀.of_succ))
      (SandwichBound.bidiff₁ hθ hm ht₀ hs₀ b₀ e₀)).mono ?_
    have e₁ : 2 ^ 1 * (C * (D * F)) + 2 ^ 1 * (C * F * D) + d ^ 2 * F * (2 ^ 1 * (C * D)) =
        (4 + 2 * d ^ 2) * (C * D * F) := by ring
    have e₂ : starConst d * (C * D) * F = (2 + d ^ 2) ^ 2 * (C * D * F) := by rw [hK]; ring
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (mul_nonneg hCD hF)
  · rw [star_c₂_eq]
    refine (SandwichBound.add (by fun_prop) (contDiff_bidiff₂ ht₀ hs₀)
      (SandwichBound.add (by fun_prop) (contDiff_bidiff₁ ht₁ hs₀)
        (SandwichBound.add (by fun_prop) (contDiff_bidiff₁ ht₀ hs₁)
          (SandwichBound.add (by fun_prop) (by fun_prop)
            (SandwichBound.add (by fun_prop) (by fun_prop)
              (SandwichBound.mul hm ht₀ hs₂ (b₀.of_le (by norm_num)) e₂)
              (SandwichBound.mul hm ht₁ hs₁ (b₁.of_le (by norm_num)) (e₁.of_le (by norm_num))))
            (SandwichBound.mul hm ht₂ hs₀ b₂ (e₀.of_le (by norm_num))))
          (SandwichBound.bidiff₁ hθ hm ht₀ hs₁ b₀.of_succ e₁))
        (SandwichBound.bidiff₁ hθ hm ht₁ hs₀ b₁ e₀.of_succ))
      (SandwichBound.bidiff₂ (N := 0) hθ hm ht₀ hs₀ b₀ e₀)).mono ?_
    have e₁ : 2 ^ 0 * (C * (D * F ^ 2)) + 2 ^ 0 * (C * F * (D * F)) + 2 ^ 0 * (C * F ^ 2 * D) +
        d ^ 2 * F * (2 ^ 0 * (C * (D * F))) + d ^ 2 * F * (2 ^ 0 * (C * F * D)) +
        d ^ 4 * F ^ 2 * (2 ^ 0 * (C * D)) = (3 + 2 * d ^ 2 + d ^ 4) * (C * D * F ^ 2) := by ring
    have e₂ : starConst d * (C * D) * F ^ 2 = (2 + d ^ 2) ^ 2 * (C * D * F ^ 2) := by
      rw [hK]; ring
    rw [e₁, e₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (mul_nonneg hCD (sq_nonneg F))

theorem Jet.SandwichBounded.add {t s : Jet ι A} (ht : t.Smooth) (hs : s.Smooth)
    (h₁ : t.SandwichBounded l r F C) (h₂ : s.SandwichBounded l r F D) :
    (t + s).SandwichBounded l r F (C + D) := by
  refine ⟨SandwichBound.add ht.1 hs.1 h₁.1 h₂.1, ?_, ?_⟩
  · rw [add_mul]
    exact SandwichBound.add ht.2.1 hs.2.1 h₁.2.1 h₂.2.1
  · rw [add_mul]
    exact SandwichBound.add ht.2.2 hs.2.2 h₁.2.2 h₂.2.2

/-- Two-sided bounds on `a₀⁻¹` and its partial derivatives of order at most two, from
`‖J a₀⁻¹ J‖ ≤ c` and bounds `C` on `J⁻¹ a₀ J⁻¹` and its derivatives, through
`∂ a₀⁻¹ = -a₀⁻¹ (∂a₀) a₀⁻¹ = -(a₀⁻¹ J) (J⁻¹ (∂a₀) J⁻¹) (J a₀⁻¹)`. -/
theorem sandwichBound_invC₀ [CompleteSpace A] {J Ji : (ι → ℝ) → A} (hJ : ∀ κ, J κ * Ji κ = 1)
    (hJ' : ∀ κ, Ji κ * J κ = 1) {a : Jet ι A} (ha : ContDiff ℝ ∞ a.c₀)
    (hu : ∀ κ, IsUnit (a.c₀ κ)) {c Ca : ℝ} (hinv : SandwichBound J J 0 c (invC₀ a))
    (ha₀ : SandwichBound Ji Ji 2 Ca a.c₀) :
    SandwichBound J J 2 (invConst₀ c Ca) (invC₀ a) := by
  have hg : ContDiff ℝ ∞ (invC₀ a) := contDiff_invC₀ ha hu
  have hd (b : ι) :
      pderiv b (invC₀ a) = fun κ ↦ -(invC₀ a κ * pderiv b a.c₀ κ * invC₀ a κ) :=
    funext fun κ ↦ pderiv_inverse (differentiableAt_of_contDiff ha κ) (hu κ) b
  have hc : 0 ≤ c := hinv.nonneg
  have hCa : 0 ≤ Ca := ha₀.nonneg
  have h1 (b : ι) : SandwichBound J J 0 (c * Ca * c) (pderiv b (invC₀ a)) := by
    rw [hd]
    refine ((SandwichBound.mul (N := 0) hJ' (by fun_prop) hg
      (SandwichBound.mul (N := 0) hJ hg (contDiff_pderiv ha b) hinv
        ((ha₀.partial b).of_le (by norm_num))) hinv).neg (by fun_prop)).mono (le_of_eq ?_)
    ring
  set c₁ := c + c * Ca * c with hc₁
  have hcc₁ : c ≤ c₁ := le_add_of_nonneg_right (by positivity)
  have g1 : SandwichBound J J 1 c₁ (invC₀ a) :=
    ⟨(hinv.mono hcc₁).le, fun b ↦ (h1 b).mono (le_add_of_nonneg_left hc)⟩
  have h2 (b : ι) : SandwichBound J J 1 (4 * (c₁ * Ca * c₁)) (pderiv b (invC₀ a)) := by
    rw [hd]
    refine ((SandwichBound.mul (N := 1) hJ' (by fun_prop) hg
      (SandwichBound.mul (N := 1) hJ hg (contDiff_pderiv ha b) g1 (ha₀.partial b)) g1).neg
        (by fun_prop)).mono (le_of_eq ?_)
    ring
  have g2 : SandwichBound J J 2 (c + 4 * (c₁ * Ca * c₁)) (invC₀ a) :=
    ⟨(hinv.mono (le_add_of_nonneg_right (by positivity))).le,
      fun b ↦ (h2 b).mono (le_add_of_nonneg_left hc)⟩
  refine g2.mono ?_
  have hu' : 0 ≤ c * Ca := mul_nonneg hc hCa
  have e : c + 4 * (c₁ * Ca * c₁) = c * (1 + 4 * (c * Ca) * (1 + c * Ca) ^ 2) := by
    rw [hc₁]; ring
  rw [e, invConst₀]
  have : 1 + 4 * (c * Ca) * (1 + c * Ca) ^ 2 ≤ 4 * (1 + c * Ca) ^ 3 := by
    nlinarith [sq_nonneg (1 + c * Ca), mul_nonneg hu' (sq_nonneg (1 + c * Ca))]
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- **The `⋆`-inverse of a jet bounded in the natural norm is bounded**: if `‖J a₀⁻¹ J‖ ≤ c`
and `a` is bounded between `J⁻¹` and `J⁻¹` with constant `C`, then `a⁻¹` is bounded between `J`
and `J` with constant `invConst d c C`. -/
theorem Jet.SandwichBounded.starInv [CompleteSpace A] {J Ji : (ι → ℝ) → A}
    (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1) (hF : 0 ≤ F)
    (hθ : ∀ a b, |θ a b| ≤ F) {a : Jet ι A} (ha : a.Smooth) (hu : ∀ κ, IsUnit (a.c₀ κ))
    {c Ca : ℝ} (hinv : SandwichBound J J 0 c (invC₀ a)) (hb : a.SandwichBounded Ji Ji F Ca) :
    (starInv θ a).SandwichBounded J J F (invConst (Fintype.card ι) c Ca) := by
  obtain ⟨ha₀, ha₁, ha₂⟩ := ha
  obtain ⟨b₀, b₁, b₂⟩ := hb
  have g0 := sandwichBound_invC₀ hJ hJ' ha₀ hu hinv b₀
  set c' := invConst₀ c Ca with hc'
  have hg0 : ContDiff ℝ ∞ (invC₀ a) := contDiff_invC₀ ha₀ hu
  have hg1 : ContDiff ℝ ∞ (invC₁ θ a) := (Jet.Smooth.starInv ⟨ha₀, ha₁, ha₂⟩ hu).2.1
  have hc : 0 ≤ c' := g0.nonneg
  have hCa : 0 ≤ Ca := b₀.nonneg
  set d := (Fintype.card ι : ℝ)
  set v := Ca * c' with hv
  have hvn : 0 ≤ v := mul_nonneg hCa hc
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  set G₁ := 4 * (1 + d ^ 2) * (Ca * c' * c') with hG₁
  have g1 : SandwichBound J J 1 (G₁ * F) (invC₁ θ a) := by
    have e : invC₁ θ a = fun κ ↦ -(invC₀ a κ * (a.c₁ κ * invC₀ a κ +
        bidiff₁ θ a.c₀ (invC₀ a) κ)) := rfl
    rw [e]
    refine ((SandwichBound.mul hJ hg0 (by fun_prop) g0.of_succ
      (SandwichBound.add (by fun_prop) (contDiff_bidiff₁ ha₀ hg0)
        (SandwichBound.mul hJ' ha₁ hg0 b₁ g0.of_succ)
        (SandwichBound.bidiff₁ hθ hJ' ha₀ hg0 b₀ g0))).neg (by fun_prop)).mono
      (le_of_eq ?_)
    rw [hG₁]
    ring
  have g2 : SandwichBound J J 0 (c' * (4 * (1 + d ^ 2) ^ 2 * v ^ 2 +
      (1 + d ^ 2 + d ^ 4) * v) * F ^ 2) (invC₂ θ a) := by
    have e : invC₂ θ a = fun κ ↦ -(invC₀ a κ * (a.c₁ κ * invC₁ θ a κ + a.c₂ κ * invC₀ a κ +
        bidiff₁ θ a.c₀ (invC₁ θ a) κ + bidiff₁ θ a.c₁ (invC₀ a) κ +
        bidiff₂ θ a.c₀ (invC₀ a) κ)) := rfl
    rw [e]
    refine ((SandwichBound.mul (N := 0) hJ hg0 (by fun_prop) (g0.of_le (by norm_num))
      (SandwichBound.add (by fun_prop) (contDiff_bidiff₂ ha₀ hg0)
        (SandwichBound.add (by fun_prop) (contDiff_bidiff₁ ha₁ hg0)
          (SandwichBound.add (by fun_prop) (contDiff_bidiff₁ ha₀ hg1)
            (SandwichBound.add (by fun_prop) (by fun_prop)
              (SandwichBound.mul hJ' ha₁ hg1 (b₁.of_le (by norm_num)) (g1.of_le (by norm_num)))
              (SandwichBound.mul hJ' ha₂ hg0 b₂ (g0.of_le (by norm_num))))
            (SandwichBound.bidiff₁ (N := 0) hθ hJ' ha₀ hg1 b₀.of_succ g1))
          (SandwichBound.bidiff₁ (N := 0) hθ hJ' ha₁ hg0 b₁ g0.of_succ))
        (SandwichBound.bidiff₂ (N := 0) hθ hJ' ha₀ hg0 b₀ g0))).neg (by fun_prop)).mono
      (le_of_eq ?_)
    rw [hv, hG₁]
    ring
  have hCG : invConst d c Ca = 4 * (1 + d ^ 2) ^ 2 * c' * (1 + v) ^ 2 := by
    rw [invConst, hv]
  have hA : 1 ≤ (1 + d ^ 2) ^ 2 := one_le_pow₀ (by linarith)
  have hB : 1 ≤ (1 + v) ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨g0.mono ?_, g1.mono ?_, g2.mono ?_⟩
  · rw [hCG]
    nlinarith [mul_le_mul hA hB zero_le_one (by positivity)]
  · rw [hCG, hG₁]
    refine mul_le_mul_of_nonneg_right ?_ hF
    have : (1 + d ^ 2) * v ≤ (1 + d ^ 2) ^ 2 * (1 + v) ^ 2 := by
      nlinarith [mul_le_mul hA hB zero_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  · rw [hCG]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg F)
    have h4 : 1 + d ^ 2 + d ^ 4 ≤ (1 + d ^ 2) ^ 2 := by nlinarith
    have : 4 * (1 + d ^ 2) ^ 2 * v ^ 2 + (1 + d ^ 2 + d ^ 4) * v ≤
        4 * (1 + d ^ 2) ^ 2 * (1 + v) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h4 hvn, sq_nonneg (1 + d ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left this hc]

end JetSandwich

/-! ### The scalar weight as a two-sided weight -/

section Scalar

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {w : (ι → ℝ) → ℝ} {k : ℤ} {N : ℕ}
  {F C : ℝ} {Y : (ι → ℝ) → A}

omit [Fintype ι] in
/-- **The scalar weight as a two-sided weight**: `‖Y‖ ≤ C w^k` is `‖w^{-k/2} Y w^{-k/2}‖ ≤ C`,
for the iterated partial derivatives as well. -/
theorem derivBound_iff_sandwichBound (hw : ∀ κ, 0 < w κ) :
    DerivBound w k N C Y ↔
      SandwichBound (fun κ ↦ ((Real.sqrt (w κ) ^ (-k) : ℝ) : ℂ) • (1 : A))
        (fun κ ↦ ((Real.sqrt (w κ) ^ (-k) : ℝ) : ℂ) • (1 : A)) N C Y := by
  have key (U : (ι → ℝ) → A) (κ : ι → ℝ) :
      ‖U κ‖ ≤ C * w κ ^ k ↔ ‖((Real.sqrt (w κ) ^ (-k) : ℝ) : ℂ) • (1 : A) * U κ *
        (((Real.sqrt (w κ) ^ (-k) : ℝ) : ℂ) • (1 : A))‖ ≤ C := by
    have hs : Real.sqrt (w κ) ^ (-k) * Real.sqrt (w κ) ^ (-k) = w κ ^ (-k) := by
      rw [← mul_zpow, Real.mul_self_sqrt (hw κ).le]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self, hs, zpow_neg,
      inv_mul_le_iff₀ (zpow_pos (hw κ) k), mul_comm C]
  induction N generalizing Y with
  | zero => exact forall_congr' (key Y)
  | succ N ih => exact and_congr (forall_congr' (key Y)) (forall_congr' fun a ↦ ih)

omit [Fintype ι] in
/-- **The scalar weight as a two-sided weight**, for jets. -/
theorem Jet.bounded_iff_sandwichBounded (hw : ∀ κ, 0 < w κ) {t : Jet ι A} :
    t.Bounded w F k C ↔
      t.SandwichBounded (fun κ ↦ ((Real.sqrt (w κ) ^ (-k) : ℝ) : ℂ) • (1 : A))
        (fun κ ↦ ((Real.sqrt (w κ) ^ (-k) : ℝ) : ℂ) • (1 : A)) F C :=
  and_congr (derivBound_iff_sandwichBound hw)
    (and_congr (derivBound_iff_sandwichBound hw) (derivBound_iff_sandwichBound hw))

omit [Fintype ι] in
/-- A jet bounded with weight `w` is bounded between `w^{-1/2}` and `w^{-1/2}`. -/
theorem Jet.Bounded.sandwichBounded (hw : ∀ κ, 0 < w κ) {t : Jet ι A}
    (h : t.Bounded w F 1 C) :
    t.SandwichBounded (fun κ ↦ (Real.sqrt (w κ) : ℂ)⁻¹ • (1 : A))
      (fun κ ↦ (Real.sqrt (w κ) : ℂ)⁻¹ • (1 : A)) F C := by
  have e : (fun κ ↦ (Real.sqrt (w κ) : ℂ)⁻¹ • (1 : A)) =
      fun κ ↦ ((Real.sqrt (w κ) ^ (-(1 : ℤ)) : ℝ) : ℂ) • (1 : A) := by
    funext κ
    rw [zpow_neg_one, Complex.ofReal_inv]
  rw [e]
  exact (Jet.bounded_iff_sandwichBounded hw).1 h

end Scalar

end MagneticSymbol

/-! ### Coercive matrices relative to a weight -/

section MatrixNorms

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A matrix with `γ ‖J v‖² ≤ re ⟨v, A v⟩`, `γ > 0`, `J` invertible, is invertible. -/
theorem isUnit_of_mul_re_dotProduct_mulVec_le {A J : Matrix n n 𝕜} (hJ : IsUnit J) {γ : ℝ}
    (hγ : 0 < γ)
    (hA : ∀ v, γ * RCLike.re (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    IsUnit A := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h := hA (v - w)
  rw [mulVec_sub A, hvw, sub_self, dotProduct_zero, map_zero, re_star_dotProduct_self] at h
  have h0 : 0 ≤ ∑ i, ‖(J *ᵥ (v - w)) i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ by positivity
  have hS : ∑ i, ‖(J *ᵥ (v - w)) i‖ ^ 2 = 0 := by nlinarith
  have hJ0 : J *ᵥ (v - w) = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 hS i
      (Finset.mem_univ i)
    simpa using this
  exact sub_eq_zero.1 (mulVec_injective_iff_isUnit.2 hJ (hJ0.trans (mulVec_zero J).symm))

/-- **The inverse of a coercive matrix in the natural norm**: if `γ ‖J v‖² ≤ re ⟨v, A v⟩` with
`γ > 0` and `J` Hermitian, then `‖J A⁻¹ J‖ ≤ γ⁻¹` in the `L²` operator norm. For `x`, put
`u = A⁻¹ J x`: `γ ‖J u‖² ≤ re ⟨u, A u⟩ = re ⟨J u, x⟩ ≤ ‖J u‖ ‖x‖`. -/
theorem norm_mul_ringInverse_mul_le_of_mul_re_dotProduct_le {A J : Matrix n n 𝕜}
    (hJ : J.IsHermitian) {γ : ℝ} (hγ : 0 < γ)
    (hA : ∀ v, γ * RCLike.re (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    ‖J * Ring.inverse A * J‖ ≤ γ⁻¹ := by
  by_cases hu : IsUnit A
  · refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (inv_nonneg.2 hγ.le) fun x ↦ ?_
    set u := Ring.inverse A *ᵥ (J *ᵥ x)
    have hAu : A *ᵥ u = J *ᵥ x := by
      rw [mulVec_mulVec, Ring.mul_inverse_cancel A hu, one_mulVec]
    have hJu : (J * Ring.inverse A * J) *ᵥ x = J *ᵥ u := by
      simp only [u, mulVec_mulVec, mul_assoc]
    have hsym : star u ⬝ᵥ (J *ᵥ x) = star (J *ᵥ u) ⬝ᵥ x := by
      rw [star_mulVec J u, ← dotProduct_mulVec, hJ.eq]
    have hu0 := re_star_dotProduct_nonneg (J *ᵥ u)
    have hx0 := re_star_dotProduct_nonneg x
    have h : γ * Real.sqrt (RCLike.re (star (J *ᵥ u) ⬝ᵥ (J *ᵥ u))) ^ 2 ≤
        Real.sqrt (RCLike.re (star (J *ᵥ u) ⬝ᵥ (J *ᵥ u))) *
          Real.sqrt (RCLike.re (star x ⬝ᵥ x)) := by
      rw [Real.sq_sqrt hu0]
      exact (hA u).trans ((RCLike.re_le_norm _).trans
        (by rw [hAu, hsym]; exact norm_star_dotProduct_le _ _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_inv_mul_of_mul_sq_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hγ h) 2
    rw [mul_pow, Real.sq_sqrt hu0, Real.sq_sqrt hx0, re_star_dotProduct_self,
      re_star_dotProduct_self, ← hJu] at hsq
    exact hsq
  · rw [Ring.inverse_non_unit A hu, mul_zero, zero_mul, norm_zero]
    exact inv_nonneg.2 hγ.le

/-- **The inverse of a coercive matrix**: if `c ‖v‖² ≤ re ⟨v, A v⟩` with `c > 0`, then
`‖A⁻¹‖ ≤ c⁻¹` in the `L²` operator norm (`A` is invertible by
`Matrix.isUnit_of_mul_re_dotProduct_le`). -/
theorem norm_ringInverse_le_of_mul_re_dotProduct_le {A : Matrix n n 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v : n → 𝕜, c * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    ‖Ring.inverse A‖ ≤ c⁻¹ := by
  simpa using norm_mul_ringInverse_mul_le_of_mul_re_dotProduct_le (A := A) isHermitian_one hc
    fun v ↦ by simpa using hA v

/-- `‖c M‖₁ = |c| ‖M‖₁`. -/
theorem traceNorm_smul (c : ℂ) (M : Matrix n n ℂ) : traceNorm (c • M) = ‖c‖ * traceNorm M := by
  unfold traceNorm
  rw [map_smul, LinearMap.schattenNorm_smul _ one_pos]

end Matrix

end MatrixNorms

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The change of infrared regulator in the natural norm -/

section NatRegulator

open scoped Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ}

/-- An **admissible infrared family in the natural norm** ([CA] §10.6, Definition (admissible
infrared families)): `W` for the background `H`, with constants `(γ, C_v, C₁)` at field strength
`F` and matrix weight `J` with inverse `J⁻¹ = Ji`: (a1) `H₀ + W₀ ≥ γ J²`
(`γ ‖J v‖² ≤ re ⟪v, (H₀ + W₀) v⟫`); (a2) `W` is bounded between `J⁻¹` and `J⁻¹` with constant
`C_v`; (a3) the trace norms per cell `(2π)^{-d} ∫ ‖J⁻¹ W_j J⁻¹‖₁` are at most `C₁ F^j`. -/
structure IsNatAdmissible (J Ji : (ι → ℝ) → Matrix n n ℂ) (F γ Cv C₁ : ℝ)
    (H W : Jet ι (Matrix n n ℂ)) : Prop where
  coercive : ∀ κ (v : n → ℂ),
    γ * RCLike.re (Star.star (J κ *ᵥ v) ⬝ᵥ (J κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ ((H.c₀ κ + W.c₀ κ) *ᵥ v))
  bounded : W.SandwichBounded Ji Ji F Cv
  traceNorm_c₀ : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
    ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * W.c₀ κ * Ji κ) ≤ C₁
  traceNorm_c₁ : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
    ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * W.c₁ κ * Ji κ) ≤ C₁ * F
  traceNorm_c₂ : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
    ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * W.c₂ κ * Ji κ) ≤ C₁ * F ^ 2

variable {J Ji : (ι → ℝ) → Matrix n n ℂ}

/-- (a1) makes `H₀ + W₀` invertible with `‖J (H₀ + W₀)⁻¹ J‖ ≤ γ⁻¹`. -/
theorem IsNatAdmissible.isUnit_and_sandwichBound (hJ : ∀ κ, J κ * Ji κ = 1)
    (hJ' : ∀ κ, Ji κ * J κ = 1) (hJh : ∀ κ, (J κ).IsHermitian) {F γ Cv C₁ : ℝ} (hγ : 0 < γ)
    {H W : Jet ι (Matrix n n ℂ)} (hW : IsNatAdmissible J Ji F γ Cv C₁ H W) :
    (∀ κ, IsUnit ((H + W).c₀ κ)) ∧ SandwichBound J J 0 γ⁻¹ (invC₀ (H + W)) :=
  ⟨fun κ ↦ Matrix.isUnit_of_mul_re_dotProduct_mulVec_le ⟨⟨J κ, Ji κ, hJ κ, hJ' κ⟩, rfl⟩ hγ
      (hW.coercive κ),
    fun κ ↦ Matrix.norm_mul_ringInverse_mul_le_of_mul_re_dotProduct_le (hJh κ) hγ
      (hW.coercive κ)⟩

/-- **Natural admissibility is monotone in the constants**: (a1) survives decreasing `γ`, (a2)
and (a3) survive increasing `C_v` and `C₁`. -/
theorem IsNatAdmissible.mono {F γ γ' Cv Cv' C₁ C₁' : ℝ} (hF : 0 ≤ F)
    {H W : Jet ι (Matrix n n ℂ)} (hW : IsNatAdmissible J Ji F γ Cv C₁ H W) (hγ : γ' ≤ γ)
    (hCv : Cv ≤ Cv') (hC₁ : C₁ ≤ C₁') : IsNatAdmissible J Ji F γ' Cv' C₁' H W where
  coercive κ v :=
    (mul_le_mul_of_nonneg_right hγ (Matrix.re_star_dotProduct_nonneg _)).trans
      (hW.coercive κ v)
  bounded := ⟨hW.bounded.1.mono hCv, hW.bounded.2.1.mono (by gcongr),
    hW.bounded.2.2.mono (by gcongr)⟩
  traceNorm_c₀ := hW.traceNorm_c₀.trans hC₁
  traceNorm_c₁ := hW.traceNorm_c₁.trans (by gcongr)
  traceNorm_c₂ := hW.traceNorm_c₂.trans (by gcongr)

omit [DecidableEq ι] in
/-- One term of the change of regulator in the natural norm:
`|Tr_□ (D X)| ≤ M (2π)^{-d} ∫ ‖J⁻¹ D J⁻¹‖₁` when `‖J X J‖ ≤ M` pointwise, by
`tr (D X) = tr ((J⁻¹ D J⁻¹) (J X J))` and Hölder. -/
theorem norm_traceCell_mul_le {D X : (ι → ℝ) → Matrix n n ℂ} (hD : Continuous D)
    (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1) (hJic : Continuous Ji) {M : ℝ}
    (hXb : ∀ κ, ‖J κ * X κ * J κ‖ ≤ M) :
    ‖traceCell fun κ ↦ D κ * X κ‖ ≤
      M * (((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
        ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * D κ * Ji κ)) := by
  have hg : Continuous fun κ ↦ Matrix.traceNorm (Ji κ * D κ * Ji κ) :=
    Matrix.continuous_traceNorm ((hJic.mul hD).mul hJic)
  have htr (κ : ι → ℝ) :
      (D κ * X κ).trace = ((Ji κ * D κ * Ji κ) * (J κ * X κ * J κ)).trace := by
    have e : (Ji κ * D κ * Ji κ) * (J κ * X κ * J κ) = Ji κ * (D κ * X κ) * J κ := by
      calc _ = Ji κ * D κ * (Ji κ * J κ) * X κ * J κ := by simp only [mul_assoc]
        _ = _ := by
          rw [hJ' κ, mul_one]
          simp only [mul_assoc]
    rw [e, Matrix.trace_mul_comm (Ji κ * (D κ * X κ)) (J κ), ← mul_assoc (J κ) (Ji κ), hJ κ,
      one_mul]
  have h1 : ‖∫ κ in brillouinZone ι, (D κ * X κ).trace‖ ≤
      ∫ κ in brillouinZone ι, M * Matrix.traceNorm (Ji κ * D κ * Ji κ) := by
    refine norm_integral_le_of_norm_le (integrableOn_brillouinZone (hg.const_mul M))
      (Filter.Eventually.of_forall fun κ ↦ ?_)
    rw [htr κ, mul_comm M]
    exact (Matrix.norm_trace_mul_le_traceNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hXb κ) (Matrix.traceNorm_nonneg _))
  rw [integral_const_mul] at h1
  have hc : ‖((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹‖ = ((2 * Real.pi) ^ Fintype.card ι)⁻¹ := by
    rw [norm_inv, norm_pow, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  unfold traceCell
  rw [norm_mul, hc]
  calc ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ‖∫ κ in brillouinZone ι, (D κ * X κ).trace‖
      ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
          (M * ∫ κ in brillouinZone ι, Matrix.traceNorm (Ji κ * D κ * Ji κ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

omit [DecidableEq ι] in
/-- Minkowski for the trace norms per cell. -/
theorem integral_traceNorm_sub_le {U V : (ι → ℝ) → Matrix n n ℂ} (hU : Continuous U)
    (hV : Continuous V) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, Matrix.traceNorm (U κ - V κ) ≤
      ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * (∫ κ in brillouinZone ι, Matrix.traceNorm (U κ)) +
        ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, Matrix.traceNorm (V κ) := by
  have hd (G : (ι → ℝ) → Matrix n n ℂ) (hG : Continuous G) :
      IntegrableOn (fun κ ↦ Matrix.traceNorm (G κ)) (brillouinZone ι) :=
    integrableOn_brillouinZone (Matrix.continuous_traceNorm hG)
  rw [← mul_add, ← integral_add (hd U hU) (hd V hV)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono (hd _ (hU.sub hV))
    ((hd U hU).add (hd V hV)) fun κ ↦ Matrix.traceNorm_sub_le _ _) (by positivity)

/-- **Change of infrared regulator at bounded cost, in the natural norm** ([CA] §10.6, Lemma
(regulator change)). Let `θ` be antisymmetric with `|θ_{ab}| ≤ F`, `J` a Hermitian matrix weight
with continuous inverse `J⁻¹ = Ji`, and `H`, `O`, `W₀`, `W₁` quasi-periodic smooth jets of
matrix symbols (multipliers `U`, `V` with `V U = 1 = U V`) with `H` bounded between `J⁻¹` and
`J⁻¹` with constant `C_H`, `O` with constant `C_H h`, and `W₀`, `W₁` naturally admissible with
the same constants `(γ, C_v, C₁)`. Then `|τ[W₁] - τ[W₀]| ≤ C_local h F²`,
`C_local = regulatorConst d γ C_v C₁ C_H`, independently of the fibre dimension `n` and of the
weight `J`. -/
theorem norm_regulatedTrace_sub_le_nat_of_qPeriodic (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ}
    (hF : 0 ≤ F) (hθF : ∀ a b, |θ a b| ≤ F) (hJ : ∀ κ, J κ * Ji κ = 1)
    (hJ' : ∀ κ, Ji κ * J κ = 1) (hJh : ∀ κ, (J κ).IsHermitian) (hJic : Continuous Ji)
    {U V : ι → Matrix n n ℂ} (hVU : ∀ a, V a * U a = 1) (hUV : ∀ a, U a * V a = 1)
    {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth)
    (hW₁s : W₁.Smooth) (hHq : H.QPeriodic U V) (hOq : O.QPeriodic U V)
    (hW₀q : W₀.QPeriodic U V) (hW₁q : W₁.QPeriodic U V) {γ Cv C₁ CH h : ℝ}
    (hγ : 0 < γ) (hH : H.SandwichBounded Ji Ji F CH) (hO : O.SandwichBounded Ji Ji F (CH * h))
    (hW₀ : IsNatAdmissible J Ji F γ Cv C₁ H W₀) (hW₁ : IsNatAdmissible J Ji F γ Cv C₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) γ Cv C₁ CH * h * F ^ 2 := by
  obtain ⟨hu₀, hi₀⟩ := hW₀.isUnit_and_sandwichBound hJ hJ' hJh hγ
  obtain ⟨hu₁, hi₁⟩ := hW₁.isUnit_and_sandwichBound hJ hJ' hJh hγ
  rw [regulatedTrace_sub_eq_of_qPeriodic hθ hVU hUV hHs hOs hW₀s hW₁s hHq hOq hW₀q hW₁q hu₀ hu₁]
  set d := (Fintype.card ι : ℝ)
  set K := starConst d
  set CG := invConst d γ⁻¹ (CH + Cv)
  have ha₀ : (H + W₀).Smooth := hHs.add hW₀s
  have ha₁ : (H + W₁).Smooth := hHs.add hW₁s
  have hG₀ : (starInv θ (H + W₀)).Smooth := ha₀.starInv hu₀
  have hG₁ : (starInv θ (H + W₁)).Smooth := ha₁.starInv hu₁
  have hb₀ := Jet.SandwichBounded.starInv (θ := θ) hJ hJ' hF hθF ha₀ hu₀ hi₀
    (hH.add hHs hW₀s hW₀.bounded)
  have hb₁ := Jet.SandwichBounded.starInv (θ := θ) hJ hJ' hF hθF ha₁ hu₁ hi₁
    (hH.add hHs hW₁s hW₁.bounded)
  have hP := Jet.SandwichBounded.star hJ hF hθF hG₀ hOs hb₀ hO
  have hXs : (star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))).Smooth :=
    (hG₀.star hOs).star hG₁
  have hX := Jet.SandwichBounded.star hJ' hF hθF (hG₀.star hOs) hG₁ hP hb₁
  set X := star θ (star θ (starInv θ (H + W₀)) O) (starInv θ (H + W₁))
  set CX := K * (K * (CG * (CH * h)) * CG)
  have hCX : 0 ≤ CX := hX.1.nonneg
  have hc₀ : Continuous fun κ ↦ W₀.c₀ κ - W₁.c₀ κ := hW₀s.1.continuous.sub hW₁s.1.continuous
  have hc₁ : Continuous fun κ ↦ W₀.c₁ κ - W₁.c₁ κ :=
    hW₀s.2.1.continuous.sub hW₁s.2.1.continuous
  have hc₂ : Continuous fun κ ↦ W₀.c₂ κ - W₁.c₂ κ :=
    hW₀s.2.2.continuous.sub hW₁s.2.2.continuous
  have hJW {V : (ι → ℝ) → Matrix n n ℂ} (hV : Continuous V) :
      Continuous fun κ ↦ Ji κ * V κ * Ji κ :=
    (hJic.mul hV).mul hJic
  have t₀ : ‖traceCell fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ‖ ≤ CX * F ^ 2 * (2 * C₁) := by
    refine (norm_traceCell_mul_le hc₀ hJ hJ' hJic hX.2.2.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCX (sq_nonneg F))
    simp only [mul_sub, sub_mul]
    refine (integral_traceNorm_sub_le (hJW hW₀s.1.continuous) (hJW hW₁s.1.continuous)).trans ?_
    linarith [hW₀.traceNorm_c₀, hW₁.traceNorm_c₀]
  have t₁ : ‖traceCell fun κ ↦ (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ‖ ≤ CX * F * (2 * (C₁ * F)) := by
    refine (norm_traceCell_mul_le hc₁ hJ hJ' hJic hX.2.1.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCX hF)
    simp only [mul_sub, sub_mul]
    refine (integral_traceNorm_sub_le (hJW hW₀s.2.1.continuous)
      (hJW hW₁s.2.1.continuous)).trans ?_
    linarith [hW₀.traceNorm_c₁, hW₁.traceNorm_c₁]
  have t₂ : ‖traceCell fun κ ↦ (W₀.c₂ κ - W₁.c₂ κ) * X.c₀ κ‖ ≤ CX * (2 * (C₁ * F ^ 2)) := by
    refine (norm_traceCell_mul_le hc₂ hJ hJ' hJic hX.1.le).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCX
    simp only [mul_sub, sub_mul]
    refine (integral_traceNorm_sub_le (hJW hW₀s.2.2.continuous)
      (hJW hW₁s.2.2.continuous)).trans ?_
    linarith [hW₀.traceNorm_c₂, hW₁.traceNorm_c₂]
  rw [traceCell_add
    (F := fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ + (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ)
    (G := fun κ ↦ (W₀.c₂ κ - W₁.c₂ κ) * X.c₀ κ)
    ((hc₀.mul hXs.2.2.continuous).add (hc₁.mul hXs.2.1.continuous))
    (hc₂.mul hXs.1.continuous),
    traceCell_add (F := fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ)
    (G := fun κ ↦ (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ) (hc₀.mul hXs.2.2.continuous)
    (hc₁.mul hXs.2.1.continuous), norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  calc 1 / 2 * ‖traceCell (fun κ ↦ (W₀.c₀ κ - W₁.c₀ κ) * X.c₂ κ) +
        traceCell (fun κ ↦ (W₀.c₁ κ - W₁.c₁ κ) * X.c₁ κ) +
        traceCell (fun κ ↦ (W₀.c₂ κ - W₁.c₂ κ) * X.c₀ κ)‖
      ≤ 1 / 2 * (CX * F ^ 2 * (2 * C₁) + CX * F * (2 * (C₁ * F)) +
          CX * (2 * (C₁ * F ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ((norm_add₃_le).trans ?_) (by norm_num)
        exact add_le_add (add_le_add t₀ t₁) t₂
    _ = regulatorConst d γ Cv C₁ CH * h * F ^ 2 := by
        simp only [regulatorConst, CX, CG, K]
        ring

/-- **Change of infrared regulator at bounded cost, in the natural norm**, for periodic jets: the
case `U = V = 1` of `norm_regulatedTrace_sub_le_nat_of_qPeriodic`. -/
theorem norm_regulatedTrace_sub_le_nat (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F)
    (hθF : ∀ a b, |θ a b| ≤ F) (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1)
    (hJh : ∀ κ, (J κ).IsHermitian) (hJic : Continuous Ji) {H O W₀ W₁ : Jet ι (Matrix n n ℂ)}
    (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth) (hHp : H.Periodic)
    (hOp : O.Periodic) (hW₀p : W₀.Periodic) (hW₁p : W₁.Periodic) {γ Cv C₁ CH h : ℝ}
    (hγ : 0 < γ) (hH : H.SandwichBounded Ji Ji F CH) (hO : O.SandwichBounded Ji Ji F (CH * h))
    (hW₀ : IsNatAdmissible J Ji F γ Cv C₁ H W₀) (hW₁ : IsNatAdmissible J Ji F γ Cv C₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) γ Cv C₁ CH * h * F ^ 2 :=
  norm_regulatedTrace_sub_le_nat_of_qPeriodic hθ hF hθF hJ hJ' hJh hJic (fun _ ↦ mul_one _)
    (fun _ ↦ mul_one _) hHs hOs hW₀s hW₁s hHp.qPeriodic hOp.qPeriodic hW₀p.qPeriodic
    hW₁p.qPeriodic hγ hH hO hW₀ hW₁

/-- **The change of regulator between two naturally admissible families with different
constants**: both are admissible with the common constants
`(min γ₀ γ₁, max C_v⁰ C_v¹, max C₁⁰ C₁¹)`, and `|τ[W₁] - τ[W₀]| ≤ C_reg h F²`. -/
theorem norm_regulatedTrace_sub_le_of_isNatAdmissible_of_qPeriodic
    (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F) (hθF : ∀ a b, |θ a b| ≤ F)
    (hJ : ∀ κ, J κ * Ji κ = 1) (hJ' : ∀ κ, Ji κ * J κ = 1) (hJh : ∀ κ, (J κ).IsHermitian)
    (hJic : Continuous Ji) {U V : ι → Matrix n n ℂ} (hVU : ∀ a, V a * U a = 1)
    (hUV : ∀ a, U a * V a = 1) {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth)
    (hOs : O.Smooth) (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth) (hHq : H.QPeriodic U V)
    (hOq : O.QPeriodic U V) (hW₀q : W₀.QPeriodic U V) (hW₁q : W₁.QPeriodic U V)
    {γ₀ γ₁ Cv₀ Cv₁ C₁₀ C₁₁ CH h : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hH : H.SandwichBounded Ji Ji F CH) (hO : O.SandwichBounded Ji Ji F (CH * h))
    (hW₀ : IsNatAdmissible J Ji F γ₀ Cv₀ C₁₀ H W₀)
    (hW₁ : IsNatAdmissible J Ji F γ₁ Cv₁ C₁₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) (min γ₀ γ₁) (max Cv₀ Cv₁) (max C₁₀ C₁₁) CH * h * F ^ 2 :=
  norm_regulatedTrace_sub_le_nat_of_qPeriodic hθ hF hθF hJ hJ' hJh hJic hVU hUV hHs hOs hW₀s
    hW₁s hHq hOq hW₀q hW₁q (lt_min hγ₀ hγ₁) hH hO
    (hW₀.mono hF (min_le_left _ _) (le_max_left _ _) (le_max_left _ _))
    (hW₁.mono hF (min_le_right _ _) (le_max_right _ _) (le_max_right _ _))

/-- **The change of regulator between two naturally admissible families with different
constants**, for periodic jets. -/
theorem norm_regulatedTrace_sub_le_of_isNatAdmissible (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ}
    (hF : 0 ≤ F) (hθF : ∀ a b, |θ a b| ≤ F) (hJ : ∀ κ, J κ * Ji κ = 1)
    (hJ' : ∀ κ, Ji κ * J κ = 1) (hJh : ∀ κ, (J κ).IsHermitian) (hJic : Continuous Ji)
    {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth)
    (hW₁s : W₁.Smooth) (hHp : H.Periodic) (hOp : O.Periodic) (hW₀p : W₀.Periodic)
    (hW₁p : W₁.Periodic) {γ₀ γ₁ Cv₀ Cv₁ C₁₀ C₁₁ CH h : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hH : H.SandwichBounded Ji Ji F CH) (hO : O.SandwichBounded Ji Ji F (CH * h))
    (hW₀ : IsNatAdmissible J Ji F γ₀ Cv₀ C₁₀ H W₀)
    (hW₁ : IsNatAdmissible J Ji F γ₁ Cv₁ C₁₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) (min γ₀ γ₁) (max Cv₀ Cv₁) (max C₁₀ C₁₁) CH * h * F ^ 2 :=
  norm_regulatedTrace_sub_le_of_isNatAdmissible_of_qPeriodic hθ hF hθF hJ hJ' hJh hJic
    (fun _ ↦ mul_one _) (fun _ ↦ mul_one _) hHs hOs hW₀s hW₁s hHp.qPeriodic hOp.qPeriodic
    hW₀p.qPeriodic hW₁p.qPeriodic hγ₀ hγ₁ hH hO hW₀ hW₁

/-- **The comparison remainder of the one-loop drift in the natural norm** ([CA]
(one-loop-drift-3), the constant `C_cmp`): over a finite set of charged sectors `q`, each with
its matrix weight `J_q`, if a number `X` is `-∑_q τ_q[W_q] + ∑_q S_q` (the bare-trace identity),
the regulators `W_q` (Bałaban's) and `W̄_q` (the proper-time regulator) are naturally admissible
for the background `H_q`, `O_q`, and the block-mass terms obey `|S_q| ≤ C_S h F²`, then
`|X + ∑_q τ_q[W̄_q]| ≤ |sectors| (C_reg + C_S) h F²`,
`C_reg = regulatorConst d (min γ γ̄) (max C_v C̄_v) (max C₁ C̄₁) C_H`. The jets of the sector `q`
are quasi-periodic with multipliers `U_q`, `V_q`, `V_q U_q = 1 = U_q V_q`. -/
theorem norm_add_sum_regulatedTrace_le_nat_of_qPeriodic {S : Type*} [Fintype S] {θ : S → ι → ι → ℝ}
    (hθ : ∀ q a b, θ q b a = -θ q a b) {F : ℝ} (hF : 0 ≤ F) (hθF : ∀ q a b, |θ q a b| ≤ F)
    {J Ji : S → (ι → ℝ) → Matrix n n ℂ} (hJ : ∀ q κ, J q κ * Ji q κ = 1)
    (hJ' : ∀ q κ, Ji q κ * J q κ = 1) (hJh : ∀ q κ, (J q κ).IsHermitian)
    (hJic : ∀ q, Continuous (Ji q)) {U V : S → ι → Matrix n n ℂ}
    (hVU : ∀ q a, V q a * U q a = 1) (hUV : ∀ q a, U q a * V q a = 1)
    {H O W W' : S → Jet ι (Matrix n n ℂ)} (hHs : ∀ q, (H q).Smooth) (hOs : ∀ q, (O q).Smooth)
    (hWs : ∀ q, (W q).Smooth) (hWs' : ∀ q, (W' q).Smooth)
    (hHq : ∀ q, (H q).QPeriodic (U q) (V q)) (hOq : ∀ q, (O q).QPeriodic (U q) (V q))
    (hWq : ∀ q, (W q).QPeriodic (U q) (V q)) (hWq' : ∀ q, (W' q).QPeriodic (U q) (V q))
    {γ γ' Cv Cv' C₁ C₁' CH CS h : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ')
    (hH : ∀ q, (H q).SandwichBounded (Ji q) (Ji q) F CH)
    (hO : ∀ q, (O q).SandwichBounded (Ji q) (Ji q) F (CH * h))
    (hW : ∀ q, IsNatAdmissible (J q) (Ji q) F γ Cv C₁ (H q) (W q))
    (hW' : ∀ q, IsNatAdmissible (J q) (Ji q) F γ' Cv' C₁' (H q) (W' q)) {B : S → ℂ}
    (hB : ∀ q, ‖B q‖ ≤ CS * h * F ^ 2) {X : ℂ}
    (hX : X = -∑ q, regulatedTrace (θ q) (H q) (O q) (W q) + ∑ q, B q) :
    ‖X + ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q)‖ ≤
      Fintype.card S * ((regulatorConst (Fintype.card ι) (min γ' γ) (max Cv' Cv) (max C₁' C₁) CH +
        CS) * h * F ^ 2) := by
  rw [hX, show -∑ q, regulatedTrace (θ q) (H q) (O q) (W q) + ∑ q, B q +
      ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q) =
      ∑ q, (-(regulatedTrace (θ q) (H q) (O q) (W q) - regulatedTrace (θ q) (H q) (O q) (W' q)) +
        B q) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]; ring]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ ?_).trans
    (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, add_mul, add_mul]
  exact add_le_add (norm_regulatedTrace_sub_le_of_isNatAdmissible_of_qPeriodic (hθ q) hF
    (hθF q) (hJ q) (hJ' q) (hJh q) (hJic q) (hVU q) (hUV q) (hHs q) (hOs q) (hWs' q) (hWs q)
    (hHq q) (hOq q) (hWq' q) (hWq q) hγ' hγ (hH q) (hO q) (hW' q) (hW q)) (hB q)

/-- **The comparison remainder of the one-loop drift in the natural norm**, for periodic jets: the
case `U = V = 1` of `norm_add_sum_regulatedTrace_le_nat_of_qPeriodic`. -/
theorem norm_add_sum_regulatedTrace_le_nat {S : Type*} [Fintype S] {θ : S → ι → ι → ℝ}
    (hθ : ∀ q a b, θ q b a = -θ q a b) {F : ℝ} (hF : 0 ≤ F) (hθF : ∀ q a b, |θ q a b| ≤ F)
    {J Ji : S → (ι → ℝ) → Matrix n n ℂ} (hJ : ∀ q κ, J q κ * Ji q κ = 1)
    (hJ' : ∀ q κ, Ji q κ * J q κ = 1) (hJh : ∀ q κ, (J q κ).IsHermitian)
    (hJic : ∀ q, Continuous (Ji q))
    {H O W W' : S → Jet ι (Matrix n n ℂ)} (hHs : ∀ q, (H q).Smooth) (hOs : ∀ q, (O q).Smooth)
    (hWs : ∀ q, (W q).Smooth) (hWs' : ∀ q, (W' q).Smooth) (hHp : ∀ q, (H q).Periodic)
    (hOp : ∀ q, (O q).Periodic) (hWp : ∀ q, (W q).Periodic) (hWp' : ∀ q, (W' q).Periodic)
    {γ γ' Cv Cv' C₁ C₁' CH CS h : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ')
    (hH : ∀ q, (H q).SandwichBounded (Ji q) (Ji q) F CH)
    (hO : ∀ q, (O q).SandwichBounded (Ji q) (Ji q) F (CH * h))
    (hW : ∀ q, IsNatAdmissible (J q) (Ji q) F γ Cv C₁ (H q) (W q))
    (hW' : ∀ q, IsNatAdmissible (J q) (Ji q) F γ' Cv' C₁' (H q) (W' q)) {B : S → ℂ}
    (hB : ∀ q, ‖B q‖ ≤ CS * h * F ^ 2) {X : ℂ}
    (hX : X = -∑ q, regulatedTrace (θ q) (H q) (O q) (W q) + ∑ q, B q) :
    ‖X + ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q)‖ ≤
      Fintype.card S * ((regulatorConst (Fintype.card ι) (min γ' γ) (max Cv' Cv) (max C₁' C₁) CH +
        CS) * h * F ^ 2) :=
  norm_add_sum_regulatedTrace_le_nat_of_qPeriodic hθ hF hθF hJ hJ' hJh hJic
    (fun _ _ ↦ mul_one _) (fun _ _ ↦ mul_one _) hHs hOs hWs hWs' (fun q ↦ (hHp q).qPeriodic)
    (fun q ↦ (hOp q).qPeriodic) (fun q ↦ (hWp q).qPeriodic) (fun q ↦ (hWp' q).qPeriodic) hγ hγ'
    hH hO hW hW' hB hX

/-! ### The scalar weight -/

omit [Fintype ι] [DecidableEq ι] in
/-- The scalar weight `w > 0` is the matrix weight `J = w^{1/2}`: Hermitian, with two-sided
inverse `w^{-1/2}`, continuous for continuous `w`. -/
theorem sqrt_smul_one_weight {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w) :
    (∀ κ, (Real.sqrt (w κ) : ℂ) • (1 : Matrix n n ℂ) * ((Real.sqrt (w κ) : ℂ)⁻¹ • 1) = 1) ∧
      (∀ κ, (Real.sqrt (w κ) : ℂ)⁻¹ • (1 : Matrix n n ℂ) * ((Real.sqrt (w κ) : ℂ) • 1) = 1) ∧
      (∀ κ, ((Real.sqrt (w κ) : ℂ) • (1 : Matrix n n ℂ)).IsHermitian) ∧
      Continuous fun κ ↦ (Real.sqrt (w κ) : ℂ)⁻¹ • (1 : Matrix n n ℂ) := by
  have hs (κ : ι → ℝ) : (Real.sqrt (w κ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hw κ)).ne'
  refine ⟨fun κ ↦ ?_, fun κ ↦ ?_, fun κ ↦ ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs κ), one_mul, one_smul]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ (hs κ), one_mul, one_smul]
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  · exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hwc)).inv₀ hs).smul
      continuous_const

/-- **Scalar admissibility is natural admissibility** with `J = w^{1/2}`, with the same
constants. -/
theorem IsAdmissible.isNatAdmissible {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) {F γ Cv C₁ : ℝ}
    {H W : Jet ι (Matrix n n ℂ)} (hW : IsAdmissible w F γ Cv C₁ H W) :
    IsNatAdmissible (fun κ ↦ (Real.sqrt (w κ) : ℂ) • (1 : Matrix n n ℂ))
      (fun κ ↦ (Real.sqrt (w κ) : ℂ)⁻¹ • (1 : Matrix n n ℂ)) F γ Cv C₁ H W := by
  have hs (κ : ι → ℝ) :
      (Real.sqrt (w κ) : ℂ)⁻¹ * (Real.sqrt (w κ) : ℂ)⁻¹ = (((w κ)⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw κ).le, Complex.ofReal_inv]
  have htn (κ : ι → ℝ) (M : Matrix n n ℂ) :
      Matrix.traceNorm ((Real.sqrt (w κ) : ℂ)⁻¹ • (1 : Matrix n n ℂ) * M *
        ((Real.sqrt (w κ) : ℂ)⁻¹ • (1 : Matrix n n ℂ))) = Matrix.traceNorm M / w κ := by
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, hs]
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hw κ)), inv_mul_eq_div]
  have hre (κ : ι → ℝ) (v : n → ℂ) :
      RCLike.re (Star.star (((Real.sqrt (w κ) : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v) ⬝ᵥ
        (((Real.sqrt (w κ) : ℂ) • (1 : Matrix n n ℂ)) *ᵥ v)) =
        w κ * RCLike.re (Star.star v ⬝ᵥ v) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.re_star_dotProduct_self,
      Matrix.re_star_dotProduct_self, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Real.sq_sqrt (hw κ).le]
  exact
    { coercive := fun κ v ↦ by
        rw [hre, ← mul_assoc]
        exact hW.coercive κ v
      bounded := hW.bounded.sandwichBounded hw
      traceNorm_c₀ := by
        simp only [htn]
        exact hW.traceNorm_c₀
      traceNorm_c₁ := by
        simp only [htn]
        exact hW.traceNorm_c₁
      traceNorm_c₂ := by
        simp only [htn]
        exact hW.traceNorm_c₂ }

/-- **Change of infrared regulator at bounded cost** for a scalar weight. Let `θ` be
antisymmetric with `|θ_{ab}| ≤ F`, `w > 0` a continuous weight, and `H`, `O`, `W₀`, `W₁`
periodic smooth jets of matrix symbols with `H` bounded with weight `w` and constant `C_H`, `O`
with constant `C_H h`, and `W₀`, `W₁` admissible with the same constants `(γ, C_v, C₁)`. Then
`|τ[W₁] - τ[W₀]| ≤ C_local h F²`, `C_local = regulatorConst d γ C_v C₁ C_H`, independently of the
fibre dimension `n` and of the weight: `norm_regulatedTrace_sub_le_nat` with `J = w^{1/2}`. -/
theorem norm_regulatedTrace_sub_le (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ} (hF : 0 ≤ F)
    (hθF : ∀ a b, |θ a b| ≤ F) {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w)
    {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth) (hOs : O.Smooth) (hW₀s : W₀.Smooth)
    (hW₁s : W₁.Smooth) (hHp : H.Periodic) (hOp : O.Periodic) (hW₀p : W₀.Periodic)
    (hW₁p : W₁.Periodic) {γ Cv C₁ CH h : ℝ} (hγ : 0 < γ) (hH : H.Bounded w F 1 CH)
    (hO : O.Bounded w F 1 (CH * h)) (hW₀ : IsAdmissible w F γ Cv C₁ H W₀)
    (hW₁ : IsAdmissible w F γ Cv C₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) γ Cv C₁ CH * h * F ^ 2 := by
  obtain ⟨hJ, hJ', hJh, hJic⟩ := sqrt_smul_one_weight (n := n) hw hwc
  exact norm_regulatedTrace_sub_le_nat hθ hF hθF hJ hJ' hJh hJic hHs hOs hW₀s hW₁s hHp hOp
    hW₀p hW₁p hγ (hH.sandwichBounded hw) (hO.sandwichBounded hw) (hW₀.isNatAdmissible hw)
    (hW₁.isNatAdmissible hw)

/-- **The change of regulator between two admissible families with different constants**
([CA] proof of Theorem one-loop-drift): both are admissible with the common constants
`(min γ₀ γ₁, max C_v⁰ C_v¹, max C₁⁰ C₁¹)`, and `|τ[W₁] - τ[W₀]| ≤ C_reg h F²`. -/
theorem norm_regulatedTrace_sub_le_of_isAdmissible (hθ : ∀ a b, θ b a = -θ a b) {F : ℝ}
    (hF : 0 ≤ F) (hθF : ∀ a b, |θ a b| ≤ F) {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ)
    (hwc : Continuous w) {H O W₀ W₁ : Jet ι (Matrix n n ℂ)} (hHs : H.Smooth) (hOs : O.Smooth)
    (hW₀s : W₀.Smooth) (hW₁s : W₁.Smooth) (hHp : H.Periodic) (hOp : O.Periodic)
    (hW₀p : W₀.Periodic) (hW₁p : W₁.Periodic) {γ₀ γ₁ Cv₀ Cv₁ C₁₀ C₁₁ CH h : ℝ} (hγ₀ : 0 < γ₀)
    (hγ₁ : 0 < γ₁) (hH : H.Bounded w F 1 CH) (hO : O.Bounded w F 1 (CH * h))
    (hW₀ : IsAdmissible w F γ₀ Cv₀ C₁₀ H W₀) (hW₁ : IsAdmissible w F γ₁ Cv₁ C₁₁ H W₁) :
    ‖regulatedTrace θ H O W₁ - regulatedTrace θ H O W₀‖ ≤
      regulatorConst (Fintype.card ι) (min γ₀ γ₁) (max Cv₀ Cv₁) (max C₁₀ C₁₁) CH * h * F ^ 2 :=
  norm_regulatedTrace_sub_le hθ hF hθF hw hwc hHs hOs hW₀s hW₁s hHp hOp hW₀p hW₁p
    (lt_min hγ₀ hγ₁) hH hO
    (hW₀.mono hw hF (min_le_left _ _) (le_max_left _ _) (le_max_left _ _))
    (hW₁.mono hw hF (min_le_right _ _) (le_max_right _ _) (le_max_right _ _))

/-- **The comparison remainder of the one-loop drift** ([CA] (one-loop-drift-3), the constant
`C_cmp`) for a scalar weight: over a finite set of charged sectors `q`, if a number `X` is
`-∑_q τ_q[W_q] + ∑_q S_q` (the bare-trace identity), the regulators `W_q` (Bałaban's) and `W̄_q`
(the proper-time regulator) are admissible for the background `H_q`, `O_q`, and the block-mass
terms obey `|S_q| ≤ C_S h F²`, then `|X + ∑_q τ_q[W̄_q]| ≤ |sectors| (C_reg + C_S) h F²`,
`C_reg = regulatorConst d (min γ γ̄) (max C_v C̄_v) (max C₁ C̄₁) C_H`. -/
theorem norm_add_sum_regulatedTrace_le {S : Type*} [Fintype S] {θ : S → ι → ι → ℝ}
    (hθ : ∀ q a b, θ q b a = -θ q a b) {F : ℝ} (hF : 0 ≤ F) (hθF : ∀ q a b, |θ q a b| ≤ F)
    {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w)
    {H O W W' : S → Jet ι (Matrix n n ℂ)} (hHs : ∀ q, (H q).Smooth) (hOs : ∀ q, (O q).Smooth)
    (hWs : ∀ q, (W q).Smooth) (hWs' : ∀ q, (W' q).Smooth) (hHp : ∀ q, (H q).Periodic)
    (hOp : ∀ q, (O q).Periodic) (hWp : ∀ q, (W q).Periodic) (hWp' : ∀ q, (W' q).Periodic)
    {γ γ' Cv Cv' C₁ C₁' CH CS h : ℝ} (hγ : 0 < γ) (hγ' : 0 < γ')
    (hH : ∀ q, (H q).Bounded w F 1 CH) (hO : ∀ q, (O q).Bounded w F 1 (CH * h))
    (hW : ∀ q, IsAdmissible w F γ Cv C₁ (H q) (W q))
    (hW' : ∀ q, IsAdmissible w F γ' Cv' C₁' (H q) (W' q)) {B : S → ℂ}
    (hB : ∀ q, ‖B q‖ ≤ CS * h * F ^ 2) {X : ℂ}
    (hX : X = -∑ q, regulatedTrace (θ q) (H q) (O q) (W q) + ∑ q, B q) :
    ‖X + ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q)‖ ≤
      Fintype.card S * ((regulatorConst (Fintype.card ι) (min γ' γ) (max Cv' Cv) (max C₁' C₁) CH +
        CS) * h * F ^ 2) := by
  obtain ⟨hJ, hJ', hJh, hJic⟩ := sqrt_smul_one_weight (n := n) hw hwc
  exact norm_add_sum_regulatedTrace_le_nat (J := fun _ κ ↦ (Real.sqrt (w κ) : ℂ) • 1)
    (Ji := fun _ κ ↦ (Real.sqrt (w κ) : ℂ)⁻¹ • 1) hθ hF hθF (fun _ ↦ hJ) (fun _ ↦ hJ')
    (fun _ ↦ hJh) (fun _ ↦ hJic) hHs hOs hWs hWs' hHp hOp hWp hWp' hγ hγ'
    (fun q ↦ (hH q).sandwichBounded hw) (fun q ↦ (hO q).sandwichBounded hw)
    (fun q ↦ (hW q).isNatAdmissible hw) (fun q ↦ (hW' q).isNatAdmissible hw) hB hX

end NatRegulator

end MagneticSymbol
