/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc

/-!
# Localization of analytic activities by interpolation parameters

Let `G X : (ι → ℂ) → E` be activities of polymers `X ∈ 𝒳` (finite sets of blocks), holomorphic
in interpolation parameters `s ∈ ι → ℂ` on the polydisc of radius `R > 1`. Each polymer has a set
`P₀ X` of parameters set to `1`; the parameters `P` outside `P₀ X` are interpolated, and
`Y' X P` is the block set the term reaches. With the vertex `1_{P₀ X}` and unit steps,

* `T_P G (X) = Δ_P (G X) (1_{P₀ X})` (`mixedFwdDiff`), the iterated integral of the
  `P`-derivatives at `s = 1` on `P₀ X` and `0` elsewhere;
* `Loc G (Y) = ∑_{(X, P) : Y' X P = Y} T_P G (X)`.

* `sum_powerset_mixedFwdDiff_indicator`: `G X 1 = ∑_{P ⊆ P₀ Xᶜ} T_P G (X)` (Newton's formula).
* `sum_localize_eq`: `∑_Y Loc G (Y) = ∑_X G X 1` over any family of `Y` containing every `Y' X P`
  with `T_P G (X) ≠ 0`.
* `norm_localize_le` (**the resummation bound**): if `G X` is separately holomorphic on the
  polydisc (holomorphic in each parameter through every point; NLM1 only needs this, and it is
  what the one-parameter holomorphy of the primitives gives) and `‖G X s‖ ≤ B₀ e^{-κ' d X}` there,
  every term reaching `Y` has `X ⊆ Y`, `P` among the parameters `par Y` of `Y`
  (`#par Y ≤ c_p #Y`) and `d Y ≤ d X + N_c #P`, the polymers inside `Y` obey the count
  `∑_{X ⊆ Y} e^{-κ₀ d X} ≤ K₀ #Y`, `#Y ≤ c_X (d Y + 1)`, `κ₀ ≤ κ'`, and
  `(R - 1)⁻¹ ≤ e^{-(κ' - κ₀) N_c} / (2 c_p c_X)`, then
  `‖Loc G (Y)‖ ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d Y}`.

## References

* NLM1 (*The nonlinear renormalization step*) Lemma 5.2 `lem:rgnl-resummation`:
  (rgnl-finite-difference) is `mixedFwdDiff`, (rgnl-localization-sum) is `sum_localize_eq`,
  (rgnl-resummation-bound) is `norm_localize_le` with `c_p = 3`. The Cauchy estimate is
  `norm_mixedFwdDiff_le_inv_sub_one` (`(R - 1)⁻¹` per parameter, as in the paper); the paper's
  condition `R - 1 ≥ e^{N_c κ + log 6 c_X}` implies the hypothesis
  `(R - 1)⁻¹ ≤ e^{-(κ' - κ₀) N_c} / (6 c_X)` whenever `κ' - κ₀ ≤ κ`.
-/

@[expose] public section

noncomputable section

open Finset Metric Set

namespace Localization

variable {B ι E : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι]

section Algebraic

variable [AddCommGroup E]

/-- The vertex `1_{P₀}`: the parameters of `P₀` set to `1`, the others to `0`. -/
def vertex (P₀ : Finset ι) : ι → ℂ := fun p => if p ∈ P₀ then 1 else 0

/-- The interpolated term `T_P G = Δ_P G (1_{P₀})` with unit steps. -/
def interpolate (P₀ P : Finset ι) (G : (ι → ℂ) → E) : E :=
  mixedFwdDiff (fun p => Pi.single p (1 : ℂ)) P G (vertex P₀)

/-- **Newton's formula at the vertex `1_{P₀}`**: `G 1 = ∑_{P ⊆ P₀ᶜ} T_P G`. -/
theorem sum_powerset_mixedFwdDiff_indicator (P₀ : Finset ι) (G : (ι → ℂ) → E) :
    ∑ P ∈ (Finset.univ \ P₀).powerset, interpolate P₀ P G = G 1 := by
  unfold interpolate
  rw [sum_powerset_mixedFwdDiff]
  congr 1
  funext p
  by_cases hp : p ∈ P₀
  · simp [vertex, hp, Finset.sum_apply, Pi.single_apply]
  · simp [vertex, hp, Finset.sum_apply, Pi.single_apply]

/-- **The localization sum** (NLM1 (rgnl-localization-sum)): if every term with
`T_P G (X) ≠ 0` reaches a block set `Y' X P ∈ 𝒴`, then
`∑_{Y ∈ 𝒴} ∑_{(X, P) : Y' X P = Y} T_P G (X) = ∑_{X ∈ 𝒳} G X 1`. -/
theorem sum_localize_eq (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E)
    (𝒴 : Finset (Finset B))
    (h𝒴 : ∀ X ∈ 𝒳, ∀ P ⊆ Finset.univ \ P₀ X, Y' X P ∉ 𝒴 → interpolate (P₀ X) P (G X) = 0) :
    ∑ Y ∈ 𝒴, ∑ X ∈ 𝒳, ∑ P ∈ (Finset.univ \ P₀ X).powerset with Y' X P = Y,
        interpolate (P₀ X) P (G X) = ∑ X ∈ 𝒳, G X 1 := by
  rw [sum_comm]
  refine sum_congr rfl fun X hX => ?_
  rw [← sum_powerset_mixedFwdDiff_indicator (P₀ X) (G X)]
  have h1 : ∑ P ∈ (Finset.univ \ P₀ X).powerset, interpolate (P₀ X) P (G X) =
      ∑ P ∈ (Finset.univ \ P₀ X).powerset with Y' X P ∈ 𝒴, interpolate (P₀ X) P (G X) := by
    rw [sum_filter]
    refine sum_congr rfl fun P hP => ?_
    split_ifs with h
    · rfl
    · exact h𝒴 X hX P (mem_powerset.1 hP) h
  rw [h1, ← sum_fiberwise_of_maps_to (t := 𝒴) (g := Y' X) fun P hP => (mem_filter.1 hP).2]
  refine sum_congr rfl fun Y hY => ?_
  rw [filter_filter]
  exact sum_congr (filter_congr fun P _ => ⟨fun h => ⟨h ▸ hY, h⟩, fun h => h.2⟩) fun _ _ => rfl

end Algebraic

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The resummation bound** (NLM1 Lemma 5.2, (rgnl-resummation-bound)). Let the activities be
holomorphic on the polydisc of radius `R > 1` with `‖G X s‖ ≤ B₀ e^{-κ' d X}` there. Let every
term `(X, P)` reaching `Y` have `X ⊆ Y`, `P ⊆ par Y` and `d Y ≤ d X + N_c #P`, with
`#par Y ≤ c_p #Y`; let `∑_{X ∈ 𝒳, X ⊆ Y} e^{-κ₀ d X} ≤ K₀ #Y`, `#Y ≤ c_X (d Y + 1)`, `κ₀ ≤ κ'` and
`(R - 1)⁻¹ ≤ e^{-(κ' - κ₀) N_c} / (2 c_p c_X)`. Then
`‖∑_{(X, P) : Y' X P = Y} T_P G (X)‖ ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d Y}`. -/
theorem norm_localize_le (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι)
    (Y' : Finset B → Finset ι → Finset B) (G : Finset B → (ι → ℂ) → E) {R : ℝ} (hR : 1 < R)
    (hGd : ∀ X ∈ 𝒳, ∀ z ∈ univ.pi (fun _ => ball (0 : ℂ) R), ∀ i,
      DifferentiableOn ℂ (fun t => G X (Function.update z i t)) (ball 0 R))
    (d : Finset B → ℝ) {B₀ κ' κ₀ K₀ c_X N_c c_p : ℝ}
    (hG : ∀ X ∈ 𝒳, ∀ z ∈ univ.pi (fun _ => ball (0 : ℂ) R),
      ‖G X z‖ ≤ B₀ * Real.exp (-κ' * d X))
    (par : Finset B → Finset ι) (Y : Finset B)
    (hgeom : ∀ X ∈ 𝒳, ∀ P ⊆ Finset.univ \ P₀ X, Y' X P = Y →
      X ⊆ Y ∧ P ⊆ par Y ∧ d Y ≤ d X + N_c * #P)
    (hpar : (#(par Y) : ℝ) ≤ c_p * #Y)
    (hcount : ∑ X ∈ 𝒳 with X ⊆ Y, Real.exp (-κ₀ * d X) ≤ K₀ * #Y)
    (hvol : (#Y : ℝ) ≤ c_X * (d Y + 1)) (hκ : κ₀ ≤ κ') (hcp : 0 < c_p)
    (hcX : 0 < c_X) (hB₀ : 0 ≤ B₀) (hK₀' : 0 ≤ K₀)
    (hR' : (R - 1)⁻¹ ≤ Real.exp (-((κ' - κ₀) * N_c)) / (2 * c_p * c_X)) :
    ‖∑ X ∈ 𝒳, ∑ P ∈ (Finset.univ \ P₀ X).powerset with Y' X P = Y, interpolate (P₀ X) P (G X)‖ ≤
      4 * c_X * K₀ * B₀ * Real.exp (-(κ' - κ₀ - 1) * d Y) := by
  set q : ℝ := 1 / (2 * c_p * c_X) with hq
  have hq0 : 0 ≤ q := by positivity
  have hR0 : 0 < R := by linarith
  -- Cauchy's estimate for one term
  have hterm : ∀ X ∈ 𝒳, ∀ P ⊆ Finset.univ \ P₀ X, Y' X P = Y →
      ‖interpolate (P₀ X) P (G X)‖ ≤
        B₀ * Real.exp (-(κ' - κ₀) * d Y) * (Real.exp (-κ₀ * d X) * q ^ #P) := by
    intro X hX P hP hY
    obtain ⟨-, -, hdY⟩ := hgeom X hX P hP hY
    have hy : vertex (P₀ X) ∈ univ.pi (fun _ : ι => ball (0 : ℂ) R) := fun p _ => by
      unfold vertex
      split_ifs
      · simpa using hR
      · simpa using hR0
    have hyP : ∀ p ∈ P, vertex (P₀ X) p = 0 := fun p hp => by
      have := hP hp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      simp [vertex, this]
    have h := norm_mixedFwdDiff_le_inv_sub_one (hGd X hX) (hG X hX) P (fun _ _ => hR) hy hyP
    refine h.trans ?_
    rw [prod_const]
    have h2R : (R - 1)⁻¹ ≤ Real.exp (-((κ' - κ₀) * N_c)) * q := by
      rw [hq, mul_one_div]; exact hR'
    have h2R0 : 0 ≤ (R - 1)⁻¹ := inv_nonneg.2 (by linarith)
    calc B₀ * Real.exp (-κ' * d X) * (R - 1)⁻¹ ^ #P
        ≤ B₀ * Real.exp (-κ' * d X) * (Real.exp (-((κ' - κ₀) * N_c)) * q) ^ #P :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2R0 h2R _) (by positivity)
      _ = B₀ * Real.exp (-κ' * d X - (κ' - κ₀) * N_c * #P) * q ^ #P := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have e : -κ' * d X - (κ' - κ₀) * N_c * #P = -κ' * d X + #P * -((κ' - κ₀) * N_c) := by
            ring
          rw [e, Real.exp_add]
          ring
      _ ≤ B₀ * Real.exp (-(κ' - κ₀) * d Y + -κ₀ * d X) * q ^ #P := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 ?_) hB₀) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hdY (sub_nonneg.2 hκ)]
      _ = _ := by rw [Real.exp_add]; ring
  -- the sum over the terms
  have hsumP : ∑ P ∈ (par Y).powerset, q ^ #P ≤ Real.exp ((d Y + 1) / 2) := by
    have h := sum_pow_mul_eq_add_pow q 1 (par Y)
    simp only [one_pow, mul_one] at h
    rw [h]
    calc (q + 1) ^ #(par Y) ≤ Real.exp q ^ #(par Y) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp q]) _
      _ = Real.exp (q * #(par Y)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((d Y + 1) / 2) := by
          refine Real.exp_le_exp.2 ?_
          calc q * #(par Y) ≤ q * (c_p * #Y) := mul_le_mul_of_nonneg_left hpar hq0
            _ ≤ q * (c_p * (c_X * (d Y + 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol hcp.le) hq0
            _ = (d Y + 1) / 2 := by rw [hq]; field_simp
  have hY1 : (#Y : ℝ) ≤ 2 * c_X * Real.exp (d Y / 2) := by
    have := Real.add_one_le_exp (d Y / 2)
    nlinarith [hvol]
  calc ‖∑ X ∈ 𝒳, ∑ P ∈ (Finset.univ \ P₀ X).powerset with Y' X P = Y, interpolate (P₀ X) P (G X)‖
      ≤ ∑ X ∈ 𝒳, ∑ P ∈ (Finset.univ \ P₀ X).powerset with Y' X P = Y,
          B₀ * Real.exp (-(κ' - κ₀) * d Y) * (Real.exp (-κ₀ * d X) * q ^ #P) :=
        (norm_sum_le _ _).trans (sum_le_sum fun X hX => (norm_sum_le _ _).trans
          (sum_le_sum fun P hP => hterm X hX P (mem_powerset.1 (mem_filter.1 hP).1)
            (mem_filter.1 hP).2))
    _ ≤ ∑ X ∈ 𝒳 with X ⊆ Y, ∑ P ∈ (par Y).powerset,
          B₀ * Real.exp (-(κ' - κ₀) * d Y) * (Real.exp (-κ₀ * d X) * q ^ #P) := by
        rw [sum_filter]
        refine sum_le_sum fun X hX => ?_
        split_ifs with hXY
        · refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun _ _ _ => by positivity
          obtain ⟨hP1, hP2⟩ := mem_filter.1 hP
          exact mem_powerset.2 (hgeom X hX P (mem_powerset.1 hP1) hP2).2.1
        · refine (sum_eq_zero fun P hP => ?_).le
          obtain ⟨hP1, hP2⟩ := mem_filter.1 hP
          exact absurd (hgeom X hX P (mem_powerset.1 hP1) hP2).1 hXY
    _ = B₀ * Real.exp (-(κ' - κ₀) * d Y) *
          ((∑ X ∈ 𝒳 with X ⊆ Y, Real.exp (-κ₀ * d X)) * ∑ P ∈ (par Y).powerset, q ^ #P) := by
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun X _ => ?_
        rw [mul_sum, mul_sum]
    _ ≤ B₀ * Real.exp (-(κ' - κ₀) * d Y) *
          ((K₀ * (2 * c_X * Real.exp (d Y / 2))) * Real.exp ((d Y + 1) / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hcount.trans ?_) hsumP
          (sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_left hY1 hK₀'
    _ = 2 * Real.exp (1 / 2) * c_X * K₀ * B₀ * Real.exp (-(κ' - κ₀ - 1) * d Y) := by
        rw [show -(κ' - κ₀ - 1) * d Y = -(κ' - κ₀) * d Y + d Y / 2 + (d Y + 1) / 2 - 1 / 2 by ring,
          Real.exp_sub, Real.exp_add, Real.exp_add]
        field_simp
    _ ≤ 4 * c_X * K₀ * B₀ * Real.exp (-(κ' - κ₀ - 1) * d Y) := by
        have h2 : Real.exp (1 / 2) ≤ 2 := by
          have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
          have hm : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have h0 : 0 ≤ c_X * K₀ * B₀ * Real.exp (-(κ' - κ₀ - 1) * d Y) := by positivity
        nlinarith

end Localization
