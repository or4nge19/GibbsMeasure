/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticNaturalNorm

/-!
# Symbols at lattice spacing `η` and their natural bounds

A symbol `Y` of the unit lattice `ℤ^ι` read at spacing `η` is `k ↦ Y (η • k)`; each partial
derivative carries a factor `η` (`pderiv_comp_smul`). With `ε = latticeLaplaceSymbol` and
`ε_η(k) = η⁻² ε(η k)` (`scaledLaplaceSymbol`, the symbol of `-Δ^η`, [CA] (infrared-families-1)),
for `0 < η ≤ 1`:

* `abs_pderiv_latticeLaplaceSymbol_le`, `abs_pderiv_pderiv_latticeLaplaceSymbol_le`:
  `|∂_a ε| ≤ 2 ε^{1/2}`, `|∂_b ∂_a ε| ≤ 2` (from `pderiv_latticeLaplaceSymbol`);
* `derivBound_spacing`: **the degree-zero coefficient** `η⁻² T(η ·)` of a symbol `T` with
  `‖T‖ ≤ C ε`, `‖∂T‖ ≤ C ε^{1/2}`, `‖∂∂T‖ ≤ C` (a symbol vanishing to second order at zero
  momentum, such as `ε • 1`) is bounded to order two with the weight `1 + ε_η`, uniformly in `η`;
* `DerivBound.comp_smul`: **the coefficients of degree `n ≥ 1`** `η^{2n-2} Y(η ·)`: a symbol whose
  derivatives to order `N` are bounded by `C` stays so at spacing `η ≤ 1`, for every weight
  `w ≥ 1`;
* `Jet.bounded_spacing`: **the natural bound at spacing `η`**: the jet
  `(η⁻² T(η ·), Y₁(η ·), η² Y₂(η ·))` is bounded with the weight `1 + ε_η` uniformly in `η ≤ 1`.

With `Jet.Bounded.sandwichBounded` these are the bounds `‖J⁻¹ δ^α t^{(n)} J⁻¹‖ ≤ C |f|^n`,
`J = (1 + ε_η)^{1/2}`, of [CA] Definition (infrared families) (e), uniformly in `η ≤ 1`;
`laplace_smul_bounds` supplies the degree-zero hypotheses for `T = ε • P`, `‖P‖ ≤ 1`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition (infrared families) and its proof.
-/

@[expose] public section

open Complex Finset
open scoped ContDiff

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Partial derivatives at spacing `η` -/

section Spacing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The chain rule at spacing `η`**: `∂_a (Y(η ·))(κ) = η (∂_a Y)(η κ)`. -/
theorem pderiv_comp_smul {g : (ι → ℝ) → E} {η : ℝ} {κ : ι → ℝ}
    (hg : DifferentiableAt ℝ g (η • κ)) (a : ι) :
    pderiv a (fun κ ↦ g (η • κ)) κ = η • pderiv a g (η • κ) := by
  set e : ι → ℝ := Pi.single a 1
  have hfun : (fun t : ℝ ↦ η • (κ + t • e)) = fun t ↦ η • κ + t • (η • e) := by
    funext t
    rw [smul_add, smul_comm]
  have hp : HasDerivAt (fun t : ℝ ↦ η • (κ + t • e)) (η • e) 0 := by
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η • e)).const_add (η • κ)
  have h := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
  rw [pderiv_eq_fderiv hg, ← map_smul]
  exact pderiv_eq h

/-- `∂_a (c • Y(η ·)) = (c η) • (∂_a Y)(η ·)`. -/
theorem pderiv_smul_comp_smul {g : (ι → ℝ) → E} (hg : ContDiff ℝ ∞ g) (η c : ℝ) (a : ι)
    (κ : ι → ℝ) : pderiv a (fun κ ↦ c • g (η • κ)) κ = (c * η) • pderiv a g (η • κ) := by
  have hg' := (hg.differentiable (by simp)) (η • κ)
  have hd : DifferentiableAt ℝ (fun κ ↦ g (η • κ)) κ :=
    hg'.comp κ ((differentiableAt_id).const_smul η)
  rw [pderiv_const_smul (f := fun κ ↦ g (η • κ)) hd c a, pderiv_comp_smul hg' a, smul_smul]

/-- `∂_a (g • P) = (∂_a g) • P` for a real function `g`. -/
theorem pderiv_smul_const {g : (ι → ℝ) → ℝ} {κ : ι → ℝ} (hg : DifferentiableAt ℝ g κ) (P : E)
    (a : ι) : pderiv a (fun κ ↦ g κ • P) κ = pderiv a g κ • P := by
  have h := hg.hasFDerivAt.smul_const P
  rw [pderiv_eq_fderiv h.differentiableAt, h.fderiv, pderiv_eq_fderiv hg]
  rfl

end Spacing

/-! ### The Laplace symbol and its derivatives -/

section Laplace

/-- **The symbol of the lattice Laplacian at spacing `η`**,
`ε_η(k) = η⁻² ε(η k) = ∑_μ (4 / η²) sin² (η k_μ / 2)` ([CA] (infrared-families-1)). -/
noncomputable def scaledLaplaceSymbol (η : ℝ) (k : ι → ℝ) : ℝ :=
  (η ^ 2)⁻¹ * latticeLaplaceSymbol (η • k)

omit [DecidableEq ι] in
theorem scaledLaplaceSymbol_nonneg (η : ℝ) (k : ι → ℝ) : 0 ≤ scaledLaplaceSymbol η k :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg η)) (latticeLaplaceSymbol_nonneg _)

omit [DecidableEq ι] in
theorem contDiff_latticeLaplaceSymbol : ContDiff ℝ ∞ (latticeLaplaceSymbol (ι := ι)) := by
  unfold latticeLaplaceSymbol
  fun_prop

omit [DecidableEq ι] in
/-- One term of `ε` is at most `ε`. -/
theorem laplaceTerm_le_latticeLaplaceSymbol (κ : ι → ℝ) (a : ι) :
    4 * Real.sin (κ a / 2) ^ 2 ≤ latticeLaplaceSymbol κ :=
  Finset.single_le_sum (f := fun μ ↦ 4 * Real.sin (κ μ / 2) ^ 2) (fun _ _ ↦ by positivity)
    (Finset.mem_univ a)

/-- **`|∂_a ε| ≤ 2 ε^{1/2}`**: `(2 sin κ_a)² ≤ 4 · 4 sin² (κ_a / 2) ≤ 4 ε`. -/
theorem abs_pderiv_latticeLaplaceSymbol_le (a : ι) (κ : ι → ℝ) :
    |pderiv a (latticeLaplaceSymbol (ι := ι)) κ| ≤ 2 * Real.sqrt (latticeLaplaceSymbol κ) := by
  rw [pderiv_latticeLaplaceSymbol]
  have he := laplaceTerm_le_latticeLaplaceSymbol κ a
  have h2 : (2 * Real.sin (κ a)) ^ 2 ≤ 4 * latticeLaplaceSymbol κ := by
    rw [mul_pow, show κ a = 2 * (κ a / 2) by ring, Real.sin_two_mul]
    nlinarith [Real.cos_sq_le_one (κ a / 2), sq_nonneg (Real.sin (κ a / 2))]
  calc |2 * Real.sin (κ a)| ≤ Real.sqrt (4 * latticeLaplaceSymbol κ) := Real.abs_le_sqrt h2
    _ = 2 * Real.sqrt (latticeLaplaceSymbol κ) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

/-- `|∂_b ∂_a ε| ≤ 2`. -/
theorem abs_pderiv_pderiv_latticeLaplaceSymbol_le (a b : ι) (κ : ι → ℝ) :
    |pderiv b (pderiv a (latticeLaplaceSymbol (ι := ι))) κ| ≤ 2 := by
  rw [pderiv_pderiv_latticeLaplaceSymbol κ a b]
  split_ifs
  · rw [abs_mul, abs_two]
    nlinarith [Real.abs_cos_le_one (κ a)]
  · simp

end Laplace

/-! ### Natural bounds at spacing `η` -/

section Bounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

theorem DerivBound.nonneg_of_one {N : ℕ} {C : ℝ} {Y : (ι → ℝ) → A}
    (h : DerivBound (fun _ ↦ (1 : ℝ)) 0 N C Y) : 0 ≤ C := by
  have h0 : ‖Y 0‖ ≤ C * (fun _ ↦ (1 : ℝ)) 0 ^ (0 : ℤ) := by
    cases N with
    | zero => exact h 0
    | succ N => exact h.1 0
  simpa using (norm_nonneg _).trans h0

/-- **The degree-zero coefficient at spacing `η`** ([CA] proof of Definition (infrared
families), the cases `(n, |α|) = (0, 0), (0, 1)`): if `‖T‖ ≤ C ε`, `‖∂_a T‖ ≤ C ε^{1/2}` and
`‖∂_b ∂_a T‖ ≤ C`, then `η⁻² T(η ·)` and its derivatives to order two are bounded by
`C (1 + ε_η)`, uniformly in `0 < η ≤ 1`. -/
theorem derivBound_spacing {η : ℝ} (hη : 0 < η) {T : (ι → ℝ) → A}
    (hT : ContDiff ℝ ∞ T) {C : ℝ} (hC : 0 ≤ C) (h₀ : ∀ κ, ‖T κ‖ ≤ C * latticeLaplaceSymbol κ)
    (h₁ : ∀ a κ, ‖pderiv a T κ‖ ≤ C * Real.sqrt (latticeLaplaceSymbol κ))
    (h₂ : ∀ a b κ, ‖pderiv b (pderiv a T) κ‖ ≤ C) :
    DerivBound (fun k ↦ 1 + scaledLaplaceSymbol η k) 1 2 C
      (fun k ↦ ((η ^ 2)⁻¹ : ℝ) • T (η • k)) := by
  have hη0 : η ≠ 0 := hη.ne'
  have hd (a : ι) (k : ι → ℝ) {Y : (ι → ℝ) → A} (hY : ContDiff ℝ ∞ Y) (c : ℝ) :
      pderiv a (fun k ↦ c • Y (η • k)) k = (c * η) • pderiv a Y (η • k) :=
    pderiv_smul_comp_smul hY η c a k
  have hε (k : ι → ℝ) : (η ^ 2)⁻¹ * latticeLaplaceSymbol (η • k) = scaledLaplaceSymbol η k := rfl
  have hs (k : ι → ℝ) : Real.sqrt (scaledLaplaceSymbol η k) ≤ 1 + scaledLaplaceSymbol η k := by
    have := scaledLaplaceSymbol_nonneg η k
    nlinarith [Real.sq_sqrt this, Real.sqrt_nonneg (scaledLaplaceSymbol η k),
      sq_nonneg (Real.sqrt (scaledLaplaceSymbol η k) - 1)]
  have hpos : 0 < (η ^ 2)⁻¹ := by positivity
  refine ⟨fun k ↦ ?_, fun a ↦ ?_⟩
  · rw [zpow_one, norm_smul, Real.norm_of_nonneg hpos.le]
    calc (η ^ 2)⁻¹ * ‖T (η • k)‖ ≤ (η ^ 2)⁻¹ * (C * latticeLaplaceSymbol (η • k)) :=
          mul_le_mul_of_nonneg_left (h₀ _) hpos.le
      _ = C * scaledLaplaceSymbol η k := by rw [← hε]; ring
      _ ≤ C * (1 + scaledLaplaceSymbol η k) := by
          gcongr; linarith
  have e₁ : pderiv a (fun k ↦ ((η ^ 2)⁻¹ : ℝ) • T (η • k)) =
      fun k ↦ (η⁻¹ : ℝ) • pderiv a T (η • k) := by
    funext k
    rw [hd a k hT]
    congr 1
    field_simp
  rw [e₁]
  refine ⟨fun k ↦ ?_, fun b ↦ ?_⟩
  · rw [zpow_one, norm_smul, Real.norm_of_nonneg (inv_pos.2 hη).le]
    have hsq : η⁻¹ * Real.sqrt (latticeLaplaceSymbol (η • k)) =
        Real.sqrt (scaledLaplaceSymbol η k) := by
      rw [← hε, Real.sqrt_mul (inv_nonneg.2 (sq_nonneg η)), Real.sqrt_inv, Real.sqrt_sq hη.le]
    calc η⁻¹ * ‖pderiv a T (η • k)‖ ≤ η⁻¹ * (C * Real.sqrt (latticeLaplaceSymbol (η • k))) :=
          mul_le_mul_of_nonneg_left (h₁ a _) (inv_pos.2 hη).le
      _ = C * Real.sqrt (scaledLaplaceSymbol η k) := by rw [← hsq]; ring
      _ ≤ C * (1 + scaledLaplaceSymbol η k) := mul_le_mul_of_nonneg_left (hs k) hC
  · intro k
    rw [hd b k (contDiff_pderiv hT a), inv_mul_cancel₀ hη0, one_smul, zpow_one]
    calc ‖pderiv b (pderiv a T) (η • k)‖ ≤ C := h₂ a b _
      _ ≤ C * (1 + scaledLaplaceSymbol η k) :=
          le_mul_of_one_le_right hC (le_add_of_nonneg_right (scaledLaplaceSymbol_nonneg η k))

/-- **`ε • P` vanishes to second order at zero momentum**: for `‖P‖ ≤ 1`,
`‖ε P‖ ≤ 2 ε`, `‖∂_a (ε P)‖ ≤ 2 ε^{1/2}` and `‖∂_b ∂_a (ε P)‖ ≤ 2`, the hypotheses of
`derivBound_spacing` with `C = 2`. -/
theorem laplace_smul_bounds {P : A} (hP : ‖P‖ ≤ 1) :
    (∀ κ : ι → ℝ, ‖latticeLaplaceSymbol κ • P‖ ≤ 2 * latticeLaplaceSymbol κ) ∧
      (∀ a κ, ‖pderiv a (fun κ : ι → ℝ ↦ latticeLaplaceSymbol κ • P) κ‖ ≤
        2 * Real.sqrt (latticeLaplaceSymbol κ)) ∧
      ∀ a b κ, ‖pderiv b (pderiv a (fun κ : ι → ℝ ↦ latticeLaplaceSymbol κ • P)) κ‖ ≤ 2 := by
  have hd (g : (ι → ℝ) → ℝ) (hg : ContDiff ℝ ∞ g) (a : ι) :
      pderiv a (fun k : ι → ℝ ↦ g k • P) = fun k ↦ pderiv a g k • P :=
    funext fun k ↦ pderiv_smul_const ((hg.differentiable (by simp)) k) P a
  have hn (x : ℝ) : ‖x • P‖ ≤ |x| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg x) hP
  have hc := contDiff_latticeLaplaceSymbol (ι := ι)
  refine ⟨fun κ ↦ (hn _).trans ?_, fun a κ ↦ ?_, fun a b κ ↦ ?_⟩
  · rw [abs_of_nonneg (latticeLaplaceSymbol_nonneg κ)]
    linarith [latticeLaplaceSymbol_nonneg κ]
  · rw [hd _ hc a]
    exact (hn _).trans (abs_pderiv_latticeLaplaceSymbol_le a κ)
  · rw [hd _ hc a, hd _ (contDiff_pderiv hc a) b]
    exact (hn _).trans (abs_pderiv_pderiv_latticeLaplaceSymbol_le a b κ)

/-- The Laplace symbol at spacing `η`, `ε_η • P`, `‖P‖ ≤ 1`, and its derivatives to order two are
bounded by `2 (1 + ε_η)`. -/
theorem derivBound_spacing_laplace {η : ℝ} (hη : 0 < η) {P : A} (hP : ‖P‖ ≤ 1) :
    DerivBound (fun k : ι → ℝ ↦ 1 + scaledLaplaceSymbol η k) 1 2 2
      (fun k ↦ scaledLaplaceSymbol η k • P) := by
  obtain ⟨h₀, h₁, h₂⟩ := laplace_smul_bounds (ι := ι) hP
  have h := derivBound_spacing hη (T := fun κ : ι → ℝ ↦ latticeLaplaceSymbol κ • P)
    (contDiff_latticeLaplaceSymbol.smul contDiff_const) zero_le_two h₀ h₁ h₂
  convert h using 2 with k
  rw [smul_smul]
  rfl

/-- **Bounded symbols at spacing `η ≤ 1`**: if `Y` and its derivatives to order `N` are bounded by
`C`, so are `c • Y(η ·)`, `|c| ≤ 1`, and its derivatives, with every weight `w ≥ 1`. -/
theorem DerivBound.comp_smul {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 1 ≤ w κ) {η : ℝ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1) : ∀ {N : ℕ} {C : ℝ} {Y : (ι → ℝ) → A}, ContDiff ℝ ∞ Y →
      DerivBound (fun _ ↦ (1 : ℝ)) 0 N C Y → ∀ {c : ℝ}, |c| ≤ 1 →
        DerivBound w 1 N C (fun κ ↦ c • Y (η • κ)) := by
  have hb {C : ℝ} {Y : (ι → ℝ) → A} (hC : 0 ≤ C) (h1 : ∀ κ, ‖Y κ‖ ≤ C) {c : ℝ} (hc : |c| ≤ 1)
      (κ : ι → ℝ) : ‖c • Y (η • κ)‖ ≤ C * w κ ^ (1 : ℤ) := by
    rw [norm_smul, Real.norm_eq_abs, zpow_one]
    calc |c| * ‖Y (η • κ)‖ ≤ 1 * C := mul_le_mul hc (h1 _) (norm_nonneg _) zero_le_one
      _ ≤ C * w κ := by rw [one_mul]; exact le_mul_of_one_le_right hC (hw κ)
  intro N
  induction N with
  | zero =>
    intro C Y _ h c hc
    exact hb h.nonneg_of_one (fun κ ↦ by simpa using h κ) hc
  | succ N ih =>
    intro C Y hY h c hc
    refine ⟨hb h.nonneg_of_one (fun κ ↦ by simpa using h.1 κ) hc, fun a ↦ ?_⟩
    have hd : pderiv a (fun κ ↦ c • Y (η • κ)) = fun κ ↦ (c * η) • pderiv a Y (η • κ) :=
      funext (pderiv_smul_comp_smul hY η c a)
    rw [hd]
    refine ih (contDiff_pderiv hY a) (h.2 a) ?_
    rw [abs_mul, abs_of_nonneg hη]
    calc |c| * η ≤ 1 * 1 := mul_le_mul hc hη1 hη zero_le_one
      _ = 1 := one_mul 1

/-- **The natural bound at spacing `η`** ([CA] Definition (infrared families) (e)): if `T` vanishes
to second order at zero momentum as in `derivBound_spacing` with constant `C`, `Y₁` and its first
derivatives are bounded by `C F` and `Y₂` by `C F²`, then the jet
`(η⁻² T(η ·), Y₁(η ·), η² Y₂(η ·))` is bounded with the weight `1 + ε_η` (power one) and the
constant `C`, uniformly in `0 < η ≤ 1`. -/
theorem Jet.bounded_spacing {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {T Y₁ Y₂ : (ι → ℝ) → A}
    (hT : ContDiff ℝ ∞ T) (hY₁ : ContDiff ℝ ∞ Y₁) (hY₂ : ContDiff ℝ ∞ Y₂) {C F : ℝ}
    (hC : 0 ≤ C) (h₀ : ∀ κ, ‖T κ‖ ≤ C * latticeLaplaceSymbol κ)
    (h₁ : ∀ a κ, ‖pderiv a T κ‖ ≤ C * Real.sqrt (latticeLaplaceSymbol κ))
    (h₂ : ∀ a b κ, ‖pderiv b (pderiv a T) κ‖ ≤ C)
    (b₁ : DerivBound (fun _ ↦ (1 : ℝ)) 0 1 (C * F) Y₁)
    (b₂ : DerivBound (fun _ ↦ (1 : ℝ)) 0 0 (C * F ^ 2) Y₂) :
    (⟨fun k ↦ ((η ^ 2)⁻¹ : ℝ) • T (η • k), fun k ↦ Y₁ (η • k),
      fun k ↦ (η ^ 2 : ℝ) • Y₂ (η • k)⟩ : Jet ι A).Bounded
        (fun k ↦ 1 + scaledLaplaceSymbol η k) F 1 C := by
  have hw : ∀ k, 1 ≤ 1 + scaledLaplaceSymbol (ι := ι) η k := fun k ↦
    le_add_of_nonneg_right (scaledLaplaceSymbol_nonneg η k)
  have hη2 : |η ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  refine ⟨derivBound_spacing hη hT hC h₀ h₁ h₂, ?_, ?_⟩
  · simpa using DerivBound.comp_smul hw hη.le hη1 hY₁ b₁ (c := 1) (by simp)
  · exact DerivBound.comp_smul hw hη.le hη1 hY₂ b₂ hη2

end Bounds

end MagneticSymbol
