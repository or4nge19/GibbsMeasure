/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.RelativeBall
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogGauge
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryLog

/-!
# The relative exponential barycenter in `SU(n)`

For two families `P`, `C : κ → SU(n)` of small diameter, the unknown `h ∈ SU(n)` of the relative
barycentric condition "`1` is an exponential barycenter of `P j h C j⋆`": it exists below every
tolerance and is unique below a fixed one. The right factors `C j⋆` depend on `j`, so this is not
a barycenter of one family; it is solved through the two-background mean-log equation
(`NormedSpace.exists_ball_sum_localLog_exp_mul_exp_neg_eq_zero`). Its solution `ζ` is skew because
`-ζ` and `ζ⋆` solve the swapped equation, and traceless because `det ∘ exp = exp ∘ tr`.

* `NormedSpace.exists_star_eq_neg_of_sum_localLog_eq_zero`: the real form of the solution.
* `Matrix.trace_eq_of_det_exp_eq`, `Matrix.trace_eq_zero_of_exp_eq_exp_mul_exp_mul_exp`.
* `Matrix.exists_isExpBarycenter_mul_mul_star`: existence and local uniqueness of `h`.
-/

@[expose] public section

open NormedSpace Filter Topology
open Complex (I)
open scoped Matrix.Norms.L2Operator

/-- **Right multiplication by the adjoint of a unitary**: `‖u v⋆ - 1‖ = ‖u - v‖`. -/
theorem CStarRing.norm_mul_star_sub_one_of_mem_unitary {E : Type*} [NormedRing E] [StarRing E]
    [CStarRing E] {u v : E} (hv : v ∈ unitary E) : ‖u * star v - 1‖ = ‖u - v‖ := by
  have h : u * star v - 1 = (u - v) * ((⟨star v, Unitary.star_mem hv⟩ : unitary E) : E) := by
    change u * star v - 1 = (u - v) * star v
    rw [sub_mul, Unitary.mul_star_self_of_mem hv]
  rw [h, CStarRing.norm_mul_coe_unitary]

namespace NormedSpace

variable {A κ : Type*} [CStarAlgebra A] [Fintype κ]

variable (A) in
/-- **The real form of the two-background mean-log equation**: for skew data `X`, `Y` and a
solution `ζ` near the identity products, if the swapped equation (data `Y`, `X`) has at most one
solution below `ρ > ‖ζ‖`, then `ζ` is skew: `-ζ` and `ζ⋆` both solve the swapped equation. -/
theorem exists_star_eq_neg_of_sum_localLog_eq_zero : ∃ ε > 0, ∀ {X Y : κ → A} {ζ : A} {ρ : ℝ},
    (∀ j, star (X j) = -X j) → (∀ j, star (Y j) = -Y j) → ‖ζ‖ < ρ →
    (∀ j, ‖exp (X j) * exp ζ * exp (-Y j) - 1‖ < ε) →
    ∑ j, localLog ℂ A (exp (X j) * exp ζ * exp (-Y j)) = 0 →
    (∀ w₁ w₂ : A, ‖w₁‖ < ρ → ‖w₂‖ < ρ →
      ∑ j, localLog ℂ A (exp (Y j) * exp w₁ * exp (-X j)) = 0 →
      ∑ j, localLog ℂ A (exp (Y j) * exp w₂ * exp (-X j)) = 0 → w₁ = w₂) →
    star ζ = -ζ := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_localLog_inv ℂ A)
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 (eventually_localLog_star ℂ A)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro X Y ζ ρ hX hY hζ hM heq huniq
  have hinv (j : κ) : localLog ℂ A (exp (Y j) * exp (-ζ) * exp (-X j)) =
      -localLog ℂ A (exp (X j) * exp ζ * exp (-Y j)) := by
    have e₁ : exp (-Y j) * exp (Y j) = 1 := by simpa only [neg_neg] using exp_mul_exp_neg (-Y j)
    have e₂ : exp (-ζ) * exp ζ = 1 := by simpa only [neg_neg] using exp_mul_exp_neg (-ζ)
    have e₃ : exp (-X j) * exp (X j) = 1 := by simpa only [neg_neg] using exp_mul_exp_neg (-X j)
    let u : Aˣ := ⟨exp (X j) * exp ζ * exp (-Y j), exp (Y j) * exp (-ζ) * exp (-X j), by
      rw [show exp (X j) * exp ζ * exp (-Y j) * (exp (Y j) * exp (-ζ) * exp (-X j)) =
        exp (X j) * (exp ζ * ((exp (-Y j) * exp (Y j)) * exp (-ζ))) * exp (-X j) by
          simp only [mul_assoc], e₁, one_mul, exp_mul_exp_neg, mul_one, exp_mul_exp_neg], by
      rw [show exp (Y j) * exp (-ζ) * exp (-X j) * (exp (X j) * exp ζ * exp (-Y j)) =
        exp (Y j) * (exp (-ζ) * ((exp (-X j) * exp (X j)) * exp ζ)) * exp (-Y j) by
          simp only [mul_assoc], e₃, one_mul, e₂, mul_one, exp_mul_exp_neg]⟩
    exact h₁ (by rw [dist_eq_norm]; exact (hM j).trans_le (min_le_left _ _)) u rfl
  have hst (j : κ) : localLog ℂ A (exp (Y j) * exp (star ζ) * exp (-X j)) =
      star (localLog ℂ A (exp (X j) * exp ζ * exp (-Y j))) := by
    have hs : star (exp (X j) * exp ζ * exp (-Y j)) = exp (Y j) * exp (star ζ) * exp (-X j) := by
      simp only [star_mul, star_exp, star_neg, hX, hY, neg_neg, mul_assoc]
    rw [← hs]
    exact h₂ (by rw [dist_eq_norm]; exact (hM j).trans_le (min_le_right _ _))
  have e₁ : ∑ j, localLog ℂ A (exp (Y j) * exp (-ζ) * exp (-X j)) = 0 := by
    simp only [hinv, Finset.sum_neg_distrib, heq, neg_zero]
  have e₂ : ∑ j, localLog ℂ A (exp (Y j) * exp (star ζ) * exp (-X j)) = 0 := by
    simp only [hst, ← star_sum, heq, star_zero]
  exact huniq _ _ (by rwa [norm_star]) (by rwa [norm_neg]) e₂ e₁

end NormedSpace

namespace Matrix

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- **Equal determinants of exponentials and close arguments give equal traces**: if
`det (exp W) = det (exp Z)` and `n ‖W - Z‖ < 2π`, then `tr W = tr Z`. -/
theorem trace_eq_of_det_exp_eq {W Z : Matrix n n ℂ} (h : (exp W).det = (exp Z).det)
    (hs : Fintype.card n * ‖W - Z‖ < 2 * Real.pi) : W.trace = Z.trace := by
  have hIY : I • (-(I • (W - Z))) = W - Z := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hn : ‖-(I • (W - Z))‖ = ‖W - Z‖ := by rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hdet : (exp (I • (-(I • (W - Z))))).det = 1 := by
    rw [det_exp, det_exp, ← Complex.exp_eq_exp_ℂ] at h
    rw [hIY, det_exp, trace_sub, ← Complex.exp_eq_exp_ℂ, Complex.exp_sub, h,
      div_self (Complex.exp_ne_zero _)]
  have ht := trace_eq_zero_of_det_exp_eq_one hdet (by rw [hn]; exact hs)
  rw [trace_neg, trace_smul, smul_eq_mul, neg_eq_zero] at ht
  have h' := (mul_eq_zero.1 ht).resolve_left Complex.I_ne_zero
  rwa [trace_sub, sub_eq_zero] at h'

/-- **The solution of a determinant-one mean-log equation is traceless**: if
`exp (W j) = exp (X j) exp ζ exp (-Y j)` with `det (exp (X j)) = det (exp (-Y j)) = 1`, the
`W j` within `2π / n` of `ζ` and `∑ j, W j = 0`, then `tr ζ = 0`. -/
theorem trace_eq_zero_of_exp_eq_exp_mul_exp_mul_exp [Nonempty κ] {X Y W : κ → Matrix n n ℂ}
    {ζ : Matrix n n ℂ} (hX : ∀ j, (exp (X j)).det = 1) (hY : ∀ j, (exp (-Y j)).det = 1)
    (hW : ∀ j, exp (W j) = exp (X j) * exp ζ * exp (-Y j))
    (hs : ∀ j, Fintype.card n * ‖W j - ζ‖ < 2 * Real.pi) (hsum : ∑ j, W j = 0) :
    ζ.trace = 0 := by
  have ht (j : κ) : (W j).trace = ζ.trace :=
    trace_eq_of_det_exp_eq (by rw [hW, det_mul, det_mul, hX, hY, one_mul, mul_one]) (hs j)
  have h := congrArg Matrix.trace hsum
  rw [trace_sum, trace_zero] at h
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- **A solution of the mean-log equation gives a relative barycentric unknown**: with
`exp (X j) = P j P j₀⋆`, `exp (Y j) = C j C j₀⋆` (`Y` skew) and `W j` below `r` with
`exp (W j) = exp (X j) exp ζ exp (-Y j)` summing to `0`, `exp ζ ∈ SU(n)`, the element
`h = P j₀⁻¹ exp ζ C j₀` makes `1` an exponential barycenter within `r` of `P j h C j⋆`. -/
theorem isExpBarycenter_mul_mul_star_of_exp_eq {r : ℝ} {P C : κ → specialUnitaryGroup n ℂ}
    {j₀ : κ} {X Y W : κ → Matrix n n ℂ} {ζ : Matrix n n ℂ} (hz : exp ζ ∈ specialUnitaryGroup n ℂ)
    (hX : ∀ j, exp (X j) = (P j : Matrix n n ℂ) * star (P j₀ : Matrix n n ℂ))
    (hY : ∀ j, exp (Y j) = (C j : Matrix n n ℂ) * star (C j₀ : Matrix n n ℂ))
    (hYs : ∀ j, star (Y j) = -Y j) (hW : ∀ j, exp (W j) = exp (X j) * exp ζ * exp (-Y j))
    (hWr : ∀ j, ‖W j‖ < r) (hsum : ∑ j, W j = 0) :
    IsExpBarycenter r (fun j ↦ (P j : Matrix n n ℂ) *
      (((P j₀)⁻¹ * ⟨exp ζ, hz⟩ * C j₀ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
        star (C j : Matrix n n ℂ)) 1 := by
  refine ⟨W, hWr, fun j ↦ ?_, hsum⟩
  have hYj : exp (-Y j) = (C j₀ : Matrix n n ℂ) * star (C j : Matrix n n ℂ) := by
    rw [← hYs j, ← star_exp, hY j, star_mul, star_star]
  dsimp only
  rw [mul_one, hW j, hX j, hYj]
  change (P j : Matrix n n ℂ) * (star (P j₀ : Matrix n n ℂ) * exp ζ * C j₀) *
    star (C j : Matrix n n ℂ) = _
  simp only [mul_assoc]

/-- **A relative barycentric unknown gives a solution of the mean-log equation**: if `1` is an
exponential barycenter within `ρ` of `P j h C j⋆`, with `exp (X j) = P j P j₀⋆`,
`exp (Y j) = C j C j₀⋆` (`Y` skew) and `log ∘ exp = id` below `ρ`, then the logarithm `ζ` of
`P j₀ h C j₀⋆` from the barycenter is below `ρ` and solves `∑ j, log (e^{X j} e^ζ e^{-Y j}) = 0`. -/
theorem exists_sum_localLog_eq_zero_of_isExpBarycenter_mul_mul_star {ρ : ℝ}
    {P C : κ → specialUnitaryGroup n ℂ} {j₀ : κ} {X Y : κ → Matrix n n ℂ}
    {h : specialUnitaryGroup n ℂ}
    (hX : ∀ j, exp (X j) = (P j : Matrix n n ℂ) * star (P j₀ : Matrix n n ℂ))
    (hY : ∀ j, exp (Y j) = (C j : Matrix n n ℂ) * star (C j₀ : Matrix n n ℂ))
    (hYs : ∀ j, star (Y j) = -Y j)
    (hL : ∀ V : Matrix n n ℂ, ‖V‖ < ρ → localLog ℂ (Matrix n n ℂ) (exp V) = V)
    (hb : IsExpBarycenter ρ (fun j ↦ (P j : Matrix n n ℂ) * h * star (C j : Matrix n n ℂ)) 1) :
    ∃ ζ : Matrix n n ℂ, ‖ζ‖ < ρ ∧
      exp ζ = (P j₀ : Matrix n n ℂ) * h * star (C j₀ : Matrix n n ℂ) ∧
      ∑ j, localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ * exp (-Y j)) = 0 := by
  obtain ⟨V, hV, hVe, hVs⟩ := hb
  have hVe' (j : κ) : (P j : Matrix n n ℂ) * h * star (C j : Matrix n n ℂ) = exp (V j) := by
    simpa only [mul_one] using hVe j
  have hP : star (P j₀ : Matrix n n ℂ) * P j₀ = 1 :=
    Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 (P j₀).2).1
  have hC : star (C j₀ : Matrix n n ℂ) * C j₀ = 1 :=
    Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 (C j₀).2).1
  refine ⟨V j₀, hV j₀, (hVe' j₀).symm, ?_⟩
  have hYj (j : κ) : exp (-Y j) = (C j₀ : Matrix n n ℂ) * star (C j : Matrix n n ℂ) := by
    rw [← hYs j, ← star_exp, hY j, star_mul, star_star]
  have hj (j : κ) : exp (X j) * exp (V j₀) * exp (-Y j) = exp (V j) := by
    rw [hX j, ← hVe' j₀, hYj j, ← hVe' j]
    calc (P j : Matrix n n ℂ) * star (P j₀ : Matrix n n ℂ) *
          ((P j₀ : Matrix n n ℂ) * h * star (C j₀ : Matrix n n ℂ)) *
          ((C j₀ : Matrix n n ℂ) * star (C j : Matrix n n ℂ)) =
        (P j : Matrix n n ℂ) * (star (P j₀ : Matrix n n ℂ) * P j₀) * h *
          (star (C j₀ : Matrix n n ℂ) * C j₀) * star (C j : Matrix n n ℂ) := by
          simp only [mul_assoc]
      _ = (P j : Matrix n n ℂ) * h * star (C j : Matrix n n ℂ) := by
          rw [hP, hC, mul_one, mul_one]
  have hl (j : κ) : localLog ℂ (Matrix n n ℂ) (exp (V j)) = V j := hL (V j) (hV j)
  simp only [hj, hl]
  exact hVs


omit [Fintype κ] in
/-- **Small skew logarithms of the ratios of a near-constant `SU(n)` family**: for every `η > 0`
there is `δ > 0` such that if `Q : κ → SU(n)` has diameter below `δ`, then for every `j₀` there
are skew-Hermitian `Z j` below `η` with `exp (Z j) = Q j Q j₀⋆`. -/
theorem exists_star_eq_neg_exp_eq_mul_star_of_norm_sub_lt :
    ∀ η > 0, ∃ δ > 0, ∀ (Q : κ → specialUnitaryGroup n ℂ) (j₀ : κ),
      (∀ j j', ‖(Q j : Matrix n n ℂ) - Q j'‖ < δ) →
      ∃ Z : κ → Matrix n n ℂ, (∀ j, star (Z j) = -Z j) ∧
        (∀ j, exp (Z j) = (Q j : Matrix n n ℂ) * star (Q j₀ : Matrix n n ℂ)) ∧
          ∀ j, ‖Z j‖ < η := by
  intro η hη
  obtain ⟨han, h0, -, -, -⟩ := localLog_spec ℂ (Matrix n n ℂ)
  obtain ⟨δS, hδS, hS⟩ := exists_localLog_star_eq_neg_of_mem_specialUnitaryGroup (n := n)
  obtain ⟨θ, hθ, hθ'⟩ := Metric.continuousAt_iff.1 han.continuousAt η hη
  refine ⟨min δS θ, lt_min hδS hθ, fun Q j₀ hQ ↦ ?_⟩
  have hmem (j : κ) :
      (Q j : Matrix n n ℂ) * star (Q j₀ : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
    have h := mul_mem (Q j).2 (star (Q j₀)).2
    rwa [specialUnitaryGroup.coe_star] at h
  have hq (j : κ) : ‖(Q j : Matrix n n ℂ) * star (Q j₀ : Matrix n n ℂ) - 1‖ < min δS θ := by
    rw [CStarRing.norm_mul_star_sub_one_of_mem_unitary
      (mem_specialUnitaryGroup_iff.1 (Q j₀).2).1]
    exact hQ j j₀
  have hs (j : κ) := hS _ (hmem j) ((hq j).trans_le (min_le_left _ _))
  refine ⟨fun j ↦ localLog ℂ (Matrix n n ℂ) ((Q j : Matrix n n ℂ) * star (Q j₀ : Matrix n n ℂ)),
    fun j ↦ (hs j).1, fun j ↦ (hs j).2.2, fun j ↦ ?_⟩
  have h4 := hθ' (x := (Q j : Matrix n n ℂ) * star (Q j₀ : Matrix n n ℂ))
    (by rw [dist_eq_norm]; exact (hq j).trans_le (min_le_right _ _))
  rwa [dist_eq_norm, h0, sub_zero] at h4

/-- **Uniqueness of the relative barycentric unknown from uniqueness of the mean-log solution**:
if `log ∘ exp = id` below `ρ` and the mean-log equation of the data `X`, `Y` (with
`exp (X j) = P j P j₀⋆`, `exp (Y j) = C j C j₀⋆`, `Y` skew) has at most one solution below `ρ`,
then two `h`, `h'` making `1` an exponential barycenter within `ρ` of `P j h C j⋆` are equal. -/
theorem eq_of_isExpBarycenter_mul_mul_star {ρ : ℝ} {P C : κ → specialUnitaryGroup n ℂ}
    {j₀ : κ} {X Y : κ → Matrix n n ℂ}
    (hX : ∀ j, exp (X j) = (P j : Matrix n n ℂ) * star (P j₀ : Matrix n n ℂ))
    (hY : ∀ j, exp (Y j) = (C j : Matrix n n ℂ) * star (C j₀ : Matrix n n ℂ))
    (hYs : ∀ j, star (Y j) = -Y j)
    (hL : ∀ V : Matrix n n ℂ, ‖V‖ < ρ → localLog ℂ (Matrix n n ℂ) (exp V) = V)
    (huq : ∀ ζ₁ ζ₂ : Matrix n n ℂ, ‖ζ₁‖ < ρ → ‖ζ₂‖ < ρ →
      ∑ j, localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ₁ * exp (-Y j)) = 0 →
      ∑ j, localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ₂ * exp (-Y j)) = 0 → ζ₁ = ζ₂)
    {h h' : specialUnitaryGroup n ℂ}
    (hb : IsExpBarycenter ρ (fun j ↦ (P j : Matrix n n ℂ) * h * star (C j : Matrix n n ℂ)) 1)
    (hb' : IsExpBarycenter ρ (fun j ↦ (P j : Matrix n n ℂ) * h' * star (C j : Matrix n n ℂ)) 1) :
    h = h' := by
  obtain ⟨ζ₁, hζ₁, he₁, hs₁⟩ :=
    exists_sum_localLog_eq_zero_of_isExpBarycenter_mul_mul_star hX hY hYs hL hb
  obtain ⟨ζ₂, hζ₂, he₂, hs₂⟩ :=
    exists_sum_localLog_eq_zero_of_isExpBarycenter_mul_mul_star hX hY hYs hL hb'
  have h12 := huq ζ₁ ζ₂ hζ₁ hζ₂ hs₁ hs₂
  have hP : star (P j₀ : Matrix n n ℂ) * P j₀ = 1 :=
    Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 (P j₀).2).1
  have hC : star (C j₀ : Matrix n n ℂ) * C j₀ = 1 :=
    Unitary.star_mul_self_of_mem (mem_specialUnitaryGroup_iff.1 (C j₀).2).1
  have key (g : specialUnitaryGroup n ℂ) : star (P j₀ : Matrix n n ℂ) *
      ((P j₀ : Matrix n n ℂ) * g * star (C j₀ : Matrix n n ℂ)) * C j₀ = g := by
    calc _ = (star (P j₀ : Matrix n n ℂ) * P j₀) * g * (star (C j₀ : Matrix n n ℂ) * C j₀) := by
          simp only [mul_assoc]
      _ = g := by rw [hP, hC, one_mul, mul_one]
  have e : (P j₀ : Matrix n n ℂ) * h * star (C j₀ : Matrix n n ℂ) =
      (P j₀ : Matrix n n ℂ) * h' * star (C j₀ : Matrix n n ℂ) := by
    rw [← he₁, ← he₂, h12]
  exact Subtype.ext ((key h).symm.trans
    ((congrArg (fun Z ↦ star (P j₀ : Matrix n n ℂ) * Z * C j₀) e).trans (key h')))

variable (n κ) in
/-- **The relative barycentric unknown in `SU(n)`.** There is `ρ > 0` such that for every
`r > 0` there is `δ > 0`: for families `P`, `C : κ → SU(n)` of diameters below `δ` some
`h ∈ SU(n)` makes `1` an exponential barycenter within `r` of `P j h C j⋆`, and two such `h`
within `ρ` are equal. -/
theorem exists_isExpBarycenter_mul_mul_star [Nonempty κ] :
    ∃ ρ > 0, ∀ r > 0, ∃ δ > 0, ∀ P C : κ → specialUnitaryGroup n ℂ,
      (∀ j j', ‖(P j : Matrix n n ℂ) - P j'‖ < δ) →
      (∀ j j', ‖(C j : Matrix n n ℂ) - C j'‖ < δ) →
      (∃ h : specialUnitaryGroup n ℂ,
        IsExpBarycenter r (fun j ↦ (P j : Matrix n n ℂ) * h * star (C j : Matrix n n ℂ)) 1) ∧
      ∀ h h' : specialUnitaryGroup n ℂ,
        IsExpBarycenter ρ (fun j ↦ (P j : Matrix n n ℂ) * h * star (C j : Matrix n n ℂ)) 1 →
        IsExpBarycenter ρ (fun j ↦ (P j : Matrix n n ℂ) * h' * star (C j : Matrix n n ℂ)) 1 →
          h = h' := by
  obtain ⟨ρ₁, hρ₁, H⟩ :=
    NormedSpace.exists_ball_sum_localLog_exp_mul_exp_neg_eq_zero ℂ (Matrix n n ℂ) κ
  obtain ⟨-, -, -, hleft, -⟩ := localLog_spec ℂ (Matrix n n ℂ)
  obtain ⟨εL, hεL, hL⟩ := Metric.eventually_nhds_iff.1 hleft
  obtain ⟨εR, hεR, hR⟩ :=
    NormedSpace.exists_star_eq_neg_of_sum_localLog_eq_zero (Matrix n n ℂ) (κ := κ)
  obtain ⟨θ, hθ, hθ'⟩ := Metric.continuousAt_iff.1
    (exp_analytic (𝕂 := ℂ) (0 : Matrix n n ℂ)).continuousAt εR hεR
  refine ⟨min ρ₁ εL, lt_min hρ₁ hεL, fun r hr ↦ ?_⟩
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = min (min r θ) (min ρ₁ (1 / (Fintype.card n + 1))) :=
    ⟨_, rfl⟩
  have hr'0 : 0 < r' := by
    rw [hr']
    exact lt_min (lt_min hr hθ) (lt_min hρ₁ (by positivity))
  have hr'r : r' ≤ r := hr' ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hr'θ : r' ≤ θ := hr' ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hr'ρ : r' ≤ ρ₁ := hr' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hr'n : r' ≤ 1 / (Fintype.card n + 1) := hr' ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, -, H'⟩ := H r' hr'0
  obtain ⟨δ₂, hδ₂, hlog⟩ :=
    exists_star_eq_neg_exp_eq_mul_star_of_norm_sub_lt (n := n) (κ := κ) δ₁ hδ₁
  refine ⟨δ₂, hδ₂, fun P C hP hC ↦ ?_⟩
  obtain ⟨j₀⟩ := (inferInstance : Nonempty κ)
  obtain ⟨X, hXs, hXe, hXn⟩ := hlog P j₀ hP
  obtain ⟨Y, hYs, hYe, hYn⟩ := hlog C j₀ hC
  obtain ⟨⟨ζ, hζ, hsum, hWj⟩, huq⟩ := H' X Y hXn hYn
  obtain ⟨-, huq'⟩ := H' Y X hYn hXn
  have hM (j : κ) : ‖exp (X j) * exp ζ * exp (-Y j) - 1‖ < εR := by
    have h5 := hθ' (x := localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ * exp (-Y j)))
      (by rw [dist_zero_right]; exact (hWj j).1.trans_le hr'θ)
    rwa [(hWj j).2, exp_zero, dist_eq_norm] at h5
  have hstar : star ζ = -ζ := hR hXs hYs (hζ.trans_le hr'ρ) hM hsum huq'
  have hYj (j : κ) : exp (-Y j) = (C j₀ : Matrix n n ℂ) * star (C j : Matrix n n ℂ) := by
    rw [← hYs j, ← star_exp, hYe j, star_mul, star_star]
  have hdet (Q : κ → specialUnitaryGroup n ℂ) (j j' : κ) :
      ((Q j : Matrix n n ℂ) * star (Q j' : Matrix n n ℂ)).det = 1 := by
    have h := mul_mem (Q j).2 (star (Q j')).2
    rw [specialUnitaryGroup.coe_star] at h
    exact (mem_specialUnitaryGroup_iff.1 h).2
  have hc : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have h1 : (Fintype.card n : ℝ) * r' < 1 := by
    calc (Fintype.card n : ℝ) * r' ≤ Fintype.card n * (1 / (Fintype.card n + 1)) :=
          mul_le_mul_of_nonneg_left hr'n hc
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]
          linarith
  have htr : ζ.trace = 0 := by
    refine trace_eq_zero_of_exp_eq_exp_mul_exp_mul_exp
      (W := fun j ↦ localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ * exp (-Y j)))
      (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ (hWj j).2) (fun j ↦ ?_) hsum
    · rw [hXe j]
      exact hdet P j j₀
    · rw [hYj j]
      exact hdet C j₀ j
    · calc (Fintype.card n : ℝ) *
            ‖localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ * exp (-Y j)) - ζ‖ ≤
            Fintype.card n * (r' + r') := mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (add_le_add (hWj j).1.le hζ.le)) hc
        _ = 2 * (Fintype.card n * r') := by ring
        _ < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hz : exp ζ ∈ specialUnitaryGroup n ℂ := exp_mem_specialUnitaryGroup_of_star_eq_neg hstar htr
  have hW (j : κ) : exp (localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ * exp (-Y j))) =
      exp (X j) * exp ζ * exp (-Y j) := (hWj j).2
  have hex := (isExpBarycenter_mul_mul_star_of_exp_eq (r := r')
    (W := fun j ↦ localLog ℂ (Matrix n n ℂ) (exp (X j) * exp ζ * exp (-Y j))) hz hXe hYe hYs hW
    (fun j ↦ (hWj j).1) hsum).mono hr'r
  refine ⟨⟨_, hex⟩, fun h h' hb hb' ↦ ?_⟩
  exact eq_of_isExpBarycenter_mul_mul_star hXe hYe hYs
    (fun V hV ↦ hL (by rw [dist_zero_right]; exact hV.trans_le (min_le_right _ _)))
    (fun ζ₁ ζ₂ h₁ h₂ ↦ huq ζ₁ ζ₂ (h₁.trans_le (min_le_left _ _)) (h₂.trans_le (min_le_left _ _)))
    hb hb'

end Matrix

/-- info:
'CStarRing.norm_mul_star_sub_one_of_mem_unitary' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CStarRing.norm_mul_star_sub_one_of_mem_unitary

/-- info:
'NormedSpace.exists_star_eq_neg_of_sum_localLog_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_star_eq_neg_of_sum_localLog_eq_zero

/-- info:
'Matrix.trace_eq_of_det_exp_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.trace_eq_of_det_exp_eq

/-- info:
'Matrix.trace_eq_zero_of_exp_eq_exp_mul_exp_mul_exp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.trace_eq_zero_of_exp_eq_exp_mul_exp_mul_exp

/-- info:
'Matrix.isExpBarycenter_mul_mul_star_of_exp_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.isExpBarycenter_mul_mul_star_of_exp_eq

/-- info:
'Matrix.exists_sum_localLog_eq_zero_of_isExpBarycenter_mul_mul_star' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_sum_localLog_eq_zero_of_isExpBarycenter_mul_mul_star

/-- info:
'Matrix.exists_star_eq_neg_exp_eq_mul_star_of_norm_sub_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_star_eq_neg_exp_eq_mul_star_of_norm_sub_lt

/-- info:
'Matrix.eq_of_isExpBarycenter_mul_mul_star' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.eq_of_isExpBarycenter_mul_mul_star

/-- info:
'Matrix.exists_isExpBarycenter_mul_mul_star' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_isExpBarycenter_mul_mul_star
