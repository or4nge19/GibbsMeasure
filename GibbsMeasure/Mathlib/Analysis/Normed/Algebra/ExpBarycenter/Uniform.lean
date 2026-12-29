/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.LipschitzOnClosedBall
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Diameter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# Exponential barycenters at explicit radii, the same in every Banach algebra

The carrier's local theory of the exponential barycenter (`NormedSpace.IsExpBarycenter`) comes
from the implicit function theorem, and its radii depend on the algebra. Here they are explicit
and the same in every real (or complex) Banach algebra, whatever the size of the family (Codex
rs105 §2, Theorem U; the proof below needs no logarithm series: only the bounds of
`exp - 1 - id` of `ExpSubOne` and `ExpBarycenter/Diameter`):

* `NormedSpace.IsExpBarycenter.eq_of_le_one_eighth`: a nonempty family of units has at most one
  barycenter within `1/8`, among ALL elements of the algebra, with no condition on the family;
* `NormedSpace.exists_exp_eq_one_add`: every `1 + B` with `‖B‖ ≤ 1/12` is `exp X` with
  `‖X‖ ≤ 1/10` (Banach's fixed point theorem for `X ↦ B - (exp X - 1 - X)`);
* `NormedSpace.exists_isExpBarycenter_exp`: a nonempty family within `1/100` of `1` has a
  barycenter `exp Z` within `1/8`, `‖Z‖ ≤ 1/20` (Banach's fixed point theorem for
  `Z ↦ Z + n⁻¹ ∑ⱼ log (Y j exp (-Z))`, a `1/2`-contraction of the ball of radius `1/20`);
* `NormedSpace.exists_unitary_isExpBarycenter_one_eighth`: in a C⋆-algebra a nonempty family of
  unitaries any two of which are within `1/100` has exactly one barycenter within `1/8` among
  all elements, and it is unitary.

Also: `CStarRing.norm_sub_coe_unitary_le_two` (two unitaries are within `2`) and
`NormedSpace.isExpBarycenter_ite_mul_self` (a family of `V²`'s and `1`'s, as many of each, has the
barycenter `V = exp Z` within every `r > ‖Z‖`).
-/

@[expose] public section

open Finset Metric

/-- `e^{1/8} < 8/7`. -/
theorem Real.exp_one_div_eight_lt : Real.exp (1 / 8) < 8 / 7 :=
  (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans_eq (by norm_num)

/-- `e^{1/10} < 10/9`. -/
theorem Real.exp_one_div_ten_lt : Real.exp (1 / 10) < 10 / 9 :=
  (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans_eq (by norm_num)

/-- `e^{1/20} < 20/19`. -/
theorem Real.exp_one_div_twenty_lt : Real.exp (1 / 20) < 20 / 19 :=
  (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans_eq (by norm_num)

/-- **An average of vectors of norm at most `c` has norm at most `c`.** -/
theorem norm_inv_card_smul_sum_le_of_forall_norm_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) {c : ℝ} (h : ∀ j, ‖v j‖ ≤ c) :
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ j, v j‖ ≤ c := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos]
  calc ‖∑ j, v j‖ ≤ ∑ j, ‖v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, c := Finset.sum_le_sum fun j _ ↦ h j
    _ = Fintype.card ι * c := by simp

/-- **Two unitaries are within `2`** of each other. -/
theorem CStarRing.norm_sub_coe_unitary_le_two {A : Type*} [CStarAlgebra A] (U V : unitary A) :
    ‖(U : A) - V‖ ≤ 2 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · simp [Subsingleton.elim ((U : A) - V) 0]
  · calc ‖(U : A) - V‖ ≤ ‖(U : A)‖ + ‖(V : A)‖ := norm_sub_le _ _
      _ = 2 := by rw [CStarRing.norm_coe_unitary, CStarRing.norm_coe_unitary]; norm_num

namespace NormedSpace

variable {𝔸 ι : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [Fintype ι]

/-- **At most one barycenter within `1/8`**: a nonempty family of units has at most one
exponential barycenter within `r ≤ 1/8`, among all elements of the algebra; no condition on the
diameter of the family. If `U j = exp (X j) V = exp (X' j) V'` with `∑ X = ∑ X' = 0`, put
`H = V V'⁻¹ - 1`; then `exp X' j - exp X j = exp (X j) H`, and summing,
`n H = ∑ⱼ [(e^{X' j} - X' j) - (e^{X j} - X j) - (e^{X j} - 1) H]`, of norm at most
`n (16/49 + 1/7) ‖H‖` (`norm_exp_sub_sub_exp_sub_le`, `norm_sub_le_two_mul_norm_exp_sub_exp`),
so `H = 0`. -/
theorem IsExpBarycenter.eq_of_le_one_eighth [Nonempty ι] {r : ℝ} (hr : r ≤ 1 / 8) {U : ι → 𝔸}
    (hU : ∀ j, IsUnit (U j)) {V V' : 𝔸} (h : IsExpBarycenter r U V)
    (h' : IsExpBarycenter r U V') : V = V' := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨X, hX, hUV, hs⟩ := h
  obtain ⟨X', hX', hUV', hs'⟩ := h'
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hinv_exp (Y : 𝔸) : exp (-Y) * exp Y = 1 := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
  obtain ⟨w, hw⟩ : IsUnit V' := by
    have : V' = exp (-X' j₀) * U j₀ := by rw [hUV' j₀, ← mul_assoc, hinv_exp, one_mul]
    exact this ▸ (isUnit_exp _).mul (hU j₀)
  set H : 𝔸 := V * ↑w⁻¹ - 1 with hH
  have he (j : ι) : exp (X' j) - exp (X j) = exp (X j) * H := by
    have h1 : exp (X' j) = U j * ↑w⁻¹ := by rw [hUV' j, ← hw, mul_assoc, Units.mul_inv, mul_one]
    have h2 : U j * ↑w⁻¹ = exp (X j) * (V * ↑w⁻¹) := by rw [hUV j, mul_assoc]
    rw [h1, h2, hH, mul_sub, mul_one]
  have hb := Real.exp_one_div_eight_lt
  have hXr (j : ι) : ‖X j‖ ≤ 1 / 8 := (hX j).le.trans hr
  have hXr' (j : ι) : ‖X' j‖ ≤ 1 / 8 := (hX' j).le.trans hr
  have hE (j : ι) : ‖(exp (X j) - 1) * H‖ ≤ 1 / 7 * ‖H‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 := norm_exp_sub_one_le (X j)
    have h2 := Real.exp_le_exp.2 (hXr j)
    linarith
  have hD (j : ι) : ‖(exp (X' j) - X' j) - (exp (X j) - X j)‖ ≤ 16 / 49 * ‖H‖ := by
    have hm : Real.exp (max ‖X j‖ ‖X' j‖) - 1 ≤ 1 / 7 := by
      have := Real.exp_le_exp.2 (max_le (hXr j) (hXr' j)); linarith
    have h2 := norm_sub_le_two_mul_norm_exp_sub_exp ((hXr j).trans (by norm_num))
      ((hXr' j).trans (by norm_num))
    have h3 : ‖exp (X' j) - exp (X j)‖ ≤ 8 / 7 * ‖H‖ := by
      rw [he j, show exp (X j) * H = H + (exp (X j) - 1) * H by noncomm_ring]
      have := hE j
      calc ‖H + (exp (X j) - 1) * H‖ ≤ ‖H‖ + ‖(exp (X j) - 1) * H‖ := norm_add_le _ _
        _ ≤ 8 / 7 * ‖H‖ := by linarith
    calc _ ≤ (Real.exp (max ‖X j‖ ‖X' j‖) - 1) * ‖X' j - X j‖ :=
          norm_exp_sub_sub_exp_sub_le (X j) (X' j)
      _ ≤ 1 / 7 * (2 * (8 / 7 * ‖H‖)) :=
          mul_le_mul hm (h2.trans (by linarith)) (norm_nonneg _) (by norm_num)
      _ = 16 / 49 * ‖H‖ := by ring
  have hterm (j : ι) : (exp (X' j) - X' j) - (exp (X j) - X j) - (exp (X j) - 1) * H =
      H - (X' j - X j) := by
    rw [show (exp (X' j) - X' j) - (exp (X j) - X j) - (exp (X j) - 1) * H =
      (exp (X' j) - exp (X j)) - (X' j - X j) - (exp (X j) * H - H) by noncomm_ring, he j]
    abel
  have hsum : (Fintype.card ι : ℝ) • H =
      ∑ j, ((exp (X' j) - X' j) - (exp (X j) - X j) - (exp (X j) - 1) * H) := by
    simp only [hterm, Finset.sum_sub_distrib, hs, hs', sub_zero, Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j₀⟩
  have hle : (Fintype.card ι : ℝ) * ‖H‖ ≤ (Fintype.card ι : ℝ) * (23 / 49 * ‖H‖) := by
    calc (Fintype.card ι : ℝ) * ‖H‖ = ‖(Fintype.card ι : ℝ) • H‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ ≤ ∑ j, ‖(exp (X' j) - X' j) - (exp (X j) - X j) - (exp (X j) - 1) * H‖ := by
          rw [hsum]; exact norm_sum_le _ _
      _ ≤ ∑ _j : ι, 23 / 49 * ‖H‖ := Finset.sum_le_sum fun j _ ↦
          (norm_sub_le _ _).trans (by linarith [hD j, hE j])
      _ = (Fintype.card ι : ℝ) * (23 / 49 * ‖H‖) := by simp
  have hH0 : H = 0 := by
    have := le_of_mul_le_mul_left hle hpos
    exact norm_le_zero_iff.1 (by linarith [norm_nonneg H])
  have h1 : V * ↑w⁻¹ = 1 := sub_eq_zero.1 hH0
  rw [← hw, ← one_mul (w : 𝔸), ← h1, mul_assoc, Units.inv_mul, mul_one]

/-- **`exp` covers the closed ball of radius `1/12` about `1`** from the closed ball of radius
`1/10`: `X ↦ B - (exp X - 1 - X)` maps the ball of radius `1/10` into itself
(`Real.abs_exp_sub_one_sub_id_le`) and is a `1/2`-contraction there
(`norm_exp_sub_sub_exp_sub_le`); its fixed point is the logarithm. -/
theorem exists_exp_eq_one_add {B : 𝔸} (hB : ‖B‖ ≤ 1 / 12) :
    ∃ X : 𝔸, ‖X‖ ≤ 1 / 10 ∧ exp X = 1 + B := by
  have he := Real.exp_one_div_ten_lt
  set f : 𝔸 → 𝔸 := fun X ↦ B - (exp X - 1 - X) with hf
  have hmaps : Set.MapsTo f (closedBall 0 (1 / 10)) (closedBall 0 (1 / 10)) := by
    intro X hX
    rw [mem_closedBall_zero_iff] at hX ⊢
    have h1 := norm_exp_sub_one_sub_le X
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := ‖X‖)
      (by rw [abs_of_nonneg (norm_nonneg X)]; linarith)
    have h3 : ‖X‖ ^ 2 ≤ 1 / 100 := by nlinarith [norm_nonneg X]
    calc ‖f X‖ ≤ ‖B‖ + ‖exp X - 1 - X‖ := norm_sub_le _ _
      _ ≤ 1 / 10 := by linarith [le_abs_self (Real.exp ‖X‖ - 1 - ‖X‖)]
  have hlip : LipschitzOnWith (1 / 2) f (closedBall 0 (1 / 10)) := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun X hX X' hX' ↦ ?_
    rw [mem_closedBall_zero_iff] at hX hX'
    have hm : Real.exp (max ‖X‖ ‖X'‖) - 1 ≤ 1 / 2 := by
      have := Real.exp_le_exp.2 (max_le hX hX'); linarith
    have hd : f X - f X' = (exp X' - X') - (exp X - X) := by
      simp only [hf]; abel
    calc ‖f X - f X'‖ = ‖(exp X' - X') - (exp X - X)‖ := by rw [hd]
      _ ≤ (Real.exp (max ‖X‖ ‖X'‖) - 1) * ‖X' - X‖ :=
          norm_exp_sub_sub_exp_sub_le _ _
      _ ≤ 1 / 2 * ‖X - X'‖ := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖X - X'‖ := by norm_num
  obtain ⟨X, hX, hfix, -⟩ :=
    hlip.exists_unique_isFixedPt_mem_closedBall_of_mapsTo (by norm_num) (by norm_num) hmaps
  refine ⟨X, mem_closedBall_zero_iff.1 hX, ?_⟩
  have h : B - (exp X - 1 - X) = X := hfix
  calc exp X = 1 + B - (B - (exp X - 1 - X) - X) := by abel
    _ = 1 + B := by rw [h, sub_self, sub_zero]

/-- **A family within `1/100` of `1` has a barycenter `exp Z` within `1/8`**, `‖Z‖ ≤ 1/20`, in
every real Banach algebra, for every nonempty finite family. With `log` the inverse of `exp` of
`exists_exp_eq_one_add`, `T Z = Z + n⁻¹ ∑ⱼ log (Y j exp (-Z))` is a `1/2`-contraction of the ball
of radius `1/20` into itself (the derivative `-id` of `Z ↦ log (Y j exp (-Z))` cancels the
identity, up to `e^{1/20} - 1`, `‖Y j - 1‖` and the second order of `log`); at its fixed point
the logarithms `log (Y j exp (-Z))` sum to `0`. -/
theorem exists_isExpBarycenter_exp [Nonempty ι] {Y : ι → 𝔸} (hY : ∀ j, ‖Y j - 1‖ ≤ 1 / 100) :
    ∃ Z : 𝔸, ‖Z‖ ≤ 1 / 20 ∧ IsExpBarycenter (1 / 8) Y (exp Z) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hl (B : 𝔸) : ∃ X : 𝔸, ‖B‖ ≤ 1 / 12 → ‖X‖ ≤ 1 / 10 ∧ exp X = 1 + B := by
    by_cases hB : ‖B‖ ≤ 1 / 12
    · obtain ⟨X, h⟩ := exists_exp_eq_one_add hB
      exact ⟨X, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h hB⟩
  choose ℓ hℓ using hl
  have h10 := Real.exp_one_div_ten_lt
  have h20 := Real.exp_one_div_twenty_lt
  -- the logarithm is `id` up to `2/9` of the increment, and doubles norms at most
  have hℓlip (B B' : 𝔸) (hB : ‖B‖ ≤ 1 / 12) (hB' : ‖B'‖ ≤ 1 / 12) :
      ‖(ℓ B - ℓ B') - (B - B')‖ ≤ 2 / 9 * ‖B - B'‖ := by
    obtain ⟨h1, e1⟩ := hℓ B hB
    obtain ⟨h1', e1'⟩ := hℓ B' hB'
    have hm : Real.exp (max ‖ℓ B'‖ ‖ℓ B‖) - 1 ≤ 1 / 9 := by
      have := Real.exp_le_exp.2 (max_le h1' h1); linarith
    have h2 := norm_sub_le_two_mul_norm_exp_sub_exp (h1'.trans (by norm_num))
      (h1.trans (by norm_num))
    rw [e1, e1', add_sub_add_left_eq_sub] at h2
    have hd : (ℓ B - ℓ B') - (B - B') = -((exp (ℓ B) - ℓ B) - (exp (ℓ B') - ℓ B')) := by
      rw [e1, e1']; abel
    rw [hd, norm_neg]
    calc _ ≤ (Real.exp (max ‖ℓ B'‖ ‖ℓ B‖) - 1) * ‖ℓ B - ℓ B'‖ := norm_exp_sub_sub_exp_sub_le _ _
      _ ≤ 1 / 9 * (2 * ‖B - B'‖) := mul_le_mul hm h2 (norm_nonneg _) (by norm_num)
      _ = 2 / 9 * ‖B - B'‖ := by ring
  have hℓ0 (B : 𝔸) (hB : ‖B‖ ≤ 1 / 12) : ‖ℓ B‖ ≤ 2 * ‖B‖ := by
    obtain ⟨h1, e1⟩ := hℓ B hB
    have h2 := norm_sub_le_two_mul_norm_exp_sub_exp (a := 0) (by simp) (h1.trans (by norm_num))
    rwa [sub_zero, e1, exp_zero, add_sub_cancel_left] at h2
  -- the increments `Y j exp (-Z) - 1` stay in the ball of radius `1/12`
  have hexp1 (Z : 𝔸) (hZ : ‖Z‖ ≤ 1 / 20) : ‖exp (-Z) - 1‖ ≤ 1 / 19 := by
    have h1 := norm_exp_sub_one_le (-Z)
    have h2 := Real.exp_le_exp.2 (show ‖-Z‖ ≤ 1 / 20 by rwa [norm_neg])
    linarith
  have hB (Z : 𝔸) (hZ : ‖Z‖ ≤ 1 / 20) (j : ι) : ‖Y j * exp (-Z) - 1‖ ≤ 1 / 12 := by
    have e : Y j * exp (-Z) - 1 = (Y j - 1) * (exp (-Z) - 1) + (Y j - 1) + (exp (-Z) - 1) := by
      noncomm_ring
    have h1 := hexp1 Z hZ
    have h2 := hY j
    have h3 : ‖(Y j - 1) * (exp (-Z) - 1)‖ ≤ 1 / 100 * (1 / 19) :=
      (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) (by norm_num))
    rw [e]
    calc _ ≤ ‖(Y j - 1) * (exp (-Z) - 1) + (Y j - 1)‖ + ‖exp (-Z) - 1‖ := norm_add_le _ _
      _ ≤ ‖(Y j - 1) * (exp (-Z) - 1)‖ + ‖Y j - 1‖ + ‖exp (-Z) - 1‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 1 / 12 := by linarith
  -- the map `T` and its contraction estimate
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hpos : (0 : ℝ) < K := by rw [hK]; exact_mod_cast Fintype.card_pos
  set T : 𝔸 → 𝔸 := fun Z ↦ Z + K⁻¹ • ∑ j, ℓ (Y j * exp (-Z) - 1) with hT
  have hTlip (Z Z' : 𝔸) (hZ : ‖Z‖ ≤ 1 / 20) (hZ' : ‖Z'‖ ≤ 1 / 20) :
      ‖T Z - T Z'‖ ≤ 1 / 2 * ‖Z - Z'‖ := by
    have hD : ‖(exp (-Z) - exp (-Z')) + (Z - Z')‖ ≤ 1 / 19 * ‖Z - Z'‖ := by
      have hm : Real.exp (max ‖-Z'‖ ‖-Z‖) - 1 ≤ 1 / 19 := by
        have := Real.exp_le_exp.2 (max_le (show ‖-Z'‖ ≤ 1 / 20 by rwa [norm_neg])
          (show ‖-Z‖ ≤ 1 / 20 by rwa [norm_neg]))
        linarith
      have e : (exp (-Z) - exp (-Z')) + (Z - Z') = (exp (-Z) - -Z) - (exp (-Z') - -Z') := by
        abel
      rw [e]
      calc _ ≤ (Real.exp (max ‖-Z'‖ ‖-Z‖) - 1) * ‖-Z - -Z'‖ := norm_exp_sub_sub_exp_sub_le _ _
        _ ≤ 1 / 19 * ‖Z - Z'‖ := by
            rw [show -Z - -Z' = -(Z - Z') by abel, norm_neg (Z - Z')]
            exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    have hD' : ‖exp (-Z) - exp (-Z')‖ ≤ 20 / 19 * ‖Z - Z'‖ := by
      have e : exp (-Z) - exp (-Z') = ((exp (-Z) - exp (-Z')) + (Z - Z')) - (Z - Z') := by abel
      rw [e]
      calc _ ≤ ‖(exp (-Z) - exp (-Z')) + (Z - Z')‖ + ‖Z - Z'‖ := norm_sub_le _ _
        _ ≤ 20 / 19 * ‖Z - Z'‖ := by linarith
    have hterm (j : ι) : ‖(Z - Z') + (ℓ (Y j * exp (-Z) - 1) - ℓ (Y j * exp (-Z') - 1))‖ ≤
        1 / 2 * ‖Z - Z'‖ := by
      set B := Y j * exp (-Z) - 1 with hBdef
      set B' := Y j * exp (-Z') - 1 with hB'def
      have hBB : B - B' = (Y j - 1) * (exp (-Z) - exp (-Z')) + (exp (-Z) - exp (-Z')) := by
        rw [hBdef, hB'def]; noncomm_ring
      have hYD : ‖(Y j - 1) * (exp (-Z) - exp (-Z'))‖ ≤ 1 / 100 * (20 / 19 * ‖Z - Z'‖) :=
        (norm_mul_le _ _).trans (mul_le_mul (hY j) hD' (norm_nonneg _) (by norm_num))
      have hBn : ‖B - B'‖ ≤ 101 / 100 * (20 / 19 * ‖Z - Z'‖) := by
        rw [hBB]; refine (norm_add_le _ _).trans ?_; linarith
      have hl := hℓlip B B' (hB Z hZ j) (hB Z' hZ' j)
      have e : (Z - Z') + (ℓ B - ℓ B') = ((ℓ B - ℓ B') - (B - B')) +
          (Y j - 1) * (exp (-Z) - exp (-Z')) + ((exp (-Z) - exp (-Z')) + (Z - Z')) := by
        rw [hBB]; abel
      rw [e]
      calc _ ≤ ‖((ℓ B - ℓ B') - (B - B')) + (Y j - 1) * (exp (-Z) - exp (-Z'))‖ +
            ‖(exp (-Z) - exp (-Z')) + (Z - Z')‖ := norm_add_le _ _
        _ ≤ ‖(ℓ B - ℓ B') - (B - B')‖ + ‖(Y j - 1) * (exp (-Z) - exp (-Z'))‖ +
            ‖(exp (-Z) - exp (-Z')) + (Z - Z')‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 1 / 2 * ‖Z - Z'‖ := by linarith [norm_nonneg (Z - Z')]
    have hTd : T Z - T Z' = K⁻¹ • ∑ j, ((Z - Z') +
        (ℓ (Y j * exp (-Z) - 1) - ℓ (Y j * exp (-Z') - 1))) := by
      have hc : K⁻¹ • ∑ _j : ι, (Z - Z') = Z - Z' := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← hK,
          inv_mul_cancel₀ hpos.ne', one_smul]
      rw [Finset.sum_add_distrib, smul_add, hc, Finset.sum_sub_distrib, smul_sub]
      simp only [hT]
      abel
    rw [hTd]
    exact norm_inv_card_smul_sum_le_of_forall_norm_le _ hterm
  have hT0 : ‖T 0‖ ≤ 1 / 50 := by
    have e : T 0 = K⁻¹ • ∑ j, ℓ (Y j - 1) := by
      simp only [hT, neg_zero, exp_zero, mul_one, zero_add]
    rw [e, hK]
    refine norm_inv_card_smul_sum_le_of_forall_norm_le _ fun j ↦ ?_
    have := hℓ0 _ ((hY j).trans (by norm_num))
    linarith [hY j]
  have hmaps : Set.MapsTo T (closedBall 0 (1 / 20)) (closedBall 0 (1 / 20)) := by
    intro Z hZ
    rw [mem_closedBall_zero_iff] at hZ ⊢
    have h := hTlip Z 0 hZ (by simp)
    rw [sub_zero] at h
    calc ‖T Z‖ ≤ ‖T Z - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 / 20 := by linarith
  have hcon : LipschitzOnWith (1 / 2) T (closedBall 0 (1 / 20)) := by
    refine lipschitzOnWith_iff_norm_sub_le.2 fun Z hZ Z' hZ' ↦ ?_
    refine (hTlip _ _ (mem_closedBall_zero_iff.1 hZ) (mem_closedBall_zero_iff.1 hZ')).trans ?_
    norm_num
  obtain ⟨Z, hZ, hfix, -⟩ :=
    hcon.exists_unique_isFixedPt_mem_closedBall_of_mapsTo (by norm_num) (by norm_num) hmaps
  have hZ' := mem_closedBall_zero_iff.1 hZ
  have hs : ∑ j, ℓ (Y j * exp (-Z) - 1) = 0 := by
    have h : Z + K⁻¹ • ∑ j, ℓ (Y j * exp (-Z) - 1) = Z := hfix
    rw [add_eq_left, smul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hpos.ne')
  refine ⟨Z, hZ', fun j ↦ ℓ (Y j * exp (-Z) - 1),
    fun j ↦ (hℓ _ (hB Z hZ' j)).1.trans_lt (by norm_num), fun j ↦ ?_, hs⟩
  rw [(hℓ _ (hB Z hZ' j)).2, add_sub_cancel, mul_assoc,
    ← exp_add_of_commute (Commute.refl Z).neg_left, neg_add_cancel, exp_zero, mul_one]

/-- **A family of `V²`'s and `1`'s, as many of each, has the barycenter `V = exp Z`** within
every `r > ‖Z‖`: `V² = exp Z · V` and `1 = exp (-Z) · V`, and the logarithms `±Z` sum to zero. -/
theorem isExpBarycenter_ite_mul_self {A κ : Type*} [NormedRing A]
    [NormedAlgebra ℚ A] [CompleteSpace A] [Fintype κ] (p : κ → Prop) [DecidablePred p] {r : ℝ}
    {Z V : A} (hZ : ‖Z‖ < r) (hV : NormedSpace.exp Z = V)
    (hsum : ∑ j, (if p j then Z else -Z) = 0) :
    NormedSpace.IsExpBarycenter r (fun j ↦ if p j then V * V else 1) V := by
  subst hV
  refine ⟨fun j ↦ if p j then Z else -Z, fun j ↦ ?_, fun j ↦ ?_, hsum⟩
  · dsimp only
    split_ifs
    · exact hZ
    · rwa [norm_neg]
  · dsimp only
    split_ifs
    · rfl
    · rw [← NormedSpace.exp_add_of_commute (Commute.refl Z).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- **Faithfulness at `(1/8, 1/100)`, in every C⋆-algebra** (Codex rs105 §2, Theorem U): a
nonempty finite family of unitaries any two of which are within `1/100` has a unitary
exponential barycenter within `1/8`, and it is the only exponential barycenter within `1/8`
among ALL elements of the algebra. Constants independent of the algebra and of the size of the
family. Existence: `exists_isExpBarycenter_exp` for `U j U j₀⋆`, then right multiplication by
`U j₀`; uniqueness: `IsExpBarycenter.eq_of_le_one_eighth`; unitarity: `(V⋆)⁻¹` is a barycenter
too (with the logarithms `-X j⋆`), so it is `V`. -/
theorem exists_unitary_isExpBarycenter_one_eighth [Nonempty ι] (U : ι → unitary A)
    (hU : ∀ j k, ‖(U j : A) - U k‖ < 1 / 100) :
    ∃ V : unitary A, IsExpBarycenter (1 / 8) (fun j ↦ (U j : A)) (V : A) ∧
      ∀ W : A, IsExpBarycenter (1 / 8) (fun j ↦ (U j : A)) W → W = V := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hY (j : ι) : ‖(U j : A) * star (U j₀ : A) - 1‖ ≤ 1 / 100 := by
    have e : (U j : A) * star (U j₀ : A) - 1 =
        ((U j : A) - U j₀) * ((star (U j₀) : unitary A) : A) := by
      rw [sub_mul, Unitary.coe_star, Unitary.mul_star_self_of_mem (U j₀).2]
    rw [e, CStarRing.norm_mul_coe_unitary]
    exact (hU j j₀).le
  obtain ⟨Z, -, hZ⟩ := exists_isExpBarycenter_exp hY
  have hV := hZ.mul_right (U j₀ : A)
  have hfam : (fun j ↦ (U j : A) * star (U j₀ : A) * U j₀) = fun j ↦ (U j : A) := by
    funext j
    rw [mul_assoc, Unitary.star_mul_self_of_mem (U j₀).2, mul_one]
  rw [hfam] at hV
  have hUu (j : ι) : IsUnit (U j : A) := Unitary.isUnit_coe (U := U j)
  have huniq (W : A) (hW : IsExpBarycenter (1 / 8) (fun j ↦ (U j : A)) W) :
      W = exp Z * U j₀ := hW.eq_of_le_one_eighth le_rfl hUu hV
  have hinv_exp (Y : A) : exp (-Y) * exp Y = 1 := by
    rw [← exp_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel, exp_zero]
  have hmem : exp Z * (U j₀ : A) ∈ unitary A := by
    obtain ⟨W, hWV⟩ : IsUnit (exp Z * (U j₀ : A)) := (isUnit_exp Z).mul (hUu j₀)
    obtain ⟨X, hX, hUV, hs⟩ := hV
    rw [← hWV] at hUV ⊢
    have h₂ : IsExpBarycenter (1 / 8) (fun j ↦ (U j : A)) (star (↑W⁻¹ : A)) := by
      refine ⟨fun j ↦ -star (X j), fun j ↦ by rw [norm_neg, norm_star]; exact hX j,
        fun j ↦ ?_, by rw [Finset.sum_neg_distrib, ← star_sum, hs, star_zero, neg_zero]⟩
      have h₁ : star (U j : A) = star (W : A) * exp (star (X j)) := by
        rw [show (U j : A) = exp (X j) * W from hUV j, star_mul, star_exp]
      symm
      calc exp (-star (X j)) * star (↑W⁻¹ : A)
          = exp (-star (X j)) * star (↑W⁻¹ : A) * (star (U j : A) * U j) := by
            rw [Unitary.star_mul_self_of_mem (U j).2, mul_one]
        _ = exp (-star (X j)) * star ((W : A) * ↑W⁻¹) * exp (star (X j)) * U j := by
            rw [h₁, star_mul]; simp only [mul_assoc]
        _ = U j := by rw [Units.mul_inv, star_one, mul_one, hinv_exp, one_mul]
    have hW := h₂.eq_of_le_one_eighth le_rfl hUu ⟨X, hX, hUV, hs⟩
    have hWs : star (W : A) = ↑W⁻¹ := by rw [← hW, star_star]
    exact W.isUnit.mem_unitary_of_star_mul_self (by rw [hWs, Units.inv_mul])
  exact ⟨⟨_, hmem⟩, hV, huniq⟩

end CStar

end NormedSpace
