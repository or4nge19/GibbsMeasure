/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The response of a plaquette to a perturbation of its links

For a unitary background `U` with values in a C⋆-algebra and a perturbation `V_l = e^{Z_l} U_l`
of its links (`Z` arbitrary, not necessarily skew), the relative plaquette variable
`V_p U_p⋆` of a plaquette `p = (x; μ, ν)` (`plaquetteHolonomy`) is a product of four exponentials
(research note RS18, round 2, §9, (9.1)):

  `V_p U_p⋆ = e^{X₁} e^{X₂} e^{X₃} e^{X₄}`,
  `X₁ = Z_μ(x)`, `X₂ = Ad_{U_μ(x)} Z_ν(x + e_μ)`, `X₃ = -Ad_{U_p U_ν(x)} Z_μ(x + e_ν)`,
  `X₄ = -Ad_{U_p} Z_ν(x)`,

and `∑ X_j = (D_μZ_ν - D_νZ_μ)(x) + (1 - Ad_{U_p})(Ad_{U_ν(x)} Z_μ(x + e_ν) + Z_ν(x))` with the
covariant differences `(D_μ Z_ν)(x) = Ad_{U_μ(x)} Z_ν(x + e_μ) - Z_ν(x)` (RS18 (9.4)).

* `norm_plaquetteHolonomy_mul_star_sub_one_le`: if the four link variables are at most `a`, the
  two covariant differences at most `b` and `‖U_p - 1‖ ≤ F`, then
  `‖V_p U_p⋆ - 1‖ ≤ 2b + 4Fa + (e^{4a} - 1 - 4a)`; no commutation of the `X_j` is used (the
  product of exponentials to first order, `NormedSpace.norm_prod_exp_sub_one_sub_sum_le`).
* `norm_plaquetteHolonomy_mul_star_sub_one_le'`: the printed form
  `‖V_p U_p⋆ - 1‖ ≤ 2b + 4Fa + 8a² e^{4a}`.
* `norm_plaquetteHolonomy_mul_star_sub_one_le_of_scale` (RS18 (9.5)): at the lattice spacing `η`,
  `Z = O(η a)`, `D Z = O(η² b)`, `U_p - 1 = O(η² F)` give
  `η⁻² ‖V_p U_p⋆ - 1‖ ≤ 2b + 4ηFa + 8a² e^{4ηa}`.

This is the passage from the estimates of the H-map and of its covariant derivative (T. Bałaban,
CMP 102 (1985) 277, §G, (190)) to the plaquette estimate of CMP 122 (1989) 355, p. 360,
(1.16)–(1.17); the H-map enters through `V_l = e^{iξ 𝐇_l} U_l` (`coe_apply_eq_exp_hMap_mul`).
The estimate (190) itself is not proved here.
-/

@[expose] public section

open NormedSpace

/-- `e^s - 1 - s` is monotone on `s ≥ 0`. -/
theorem Real.exp_sub_one_sub_le_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp s - 1 - s ≤ Real.exp t - 1 - t := by
  have h₁ := Real.add_one_le_exp (t - s)
  have h₂ : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h₃ : Real.exp t = Real.exp s * Real.exp (t - s) := by
    rw [← Real.exp_add, add_sub_cancel]
  nlinarith

/-- `e^s - 1 - s ≤ s² e^s / 2` for `s ≥ 0`. -/
theorem Real.exp_sub_one_sub_le_sq_mul_exp {s : ℝ} (hs : 0 ≤ s) :
    Real.exp s - 1 - s ≤ s ^ 2 * Real.exp s / 2 := by
  have h := norm_exp_sub_one_sub_expSubOneTaylor_le (𝔸 := ℝ) 1 s
  have hT : expSubOneTaylor 1 s = s := by simp [expSubOneTaylor]
  rw [hT, ← congrFun Real.exp_eq_exp_ℝ s, Real.norm_of_nonneg hs] at h
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  simpa using h

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A]

section Response

variable (e : ι → X) (U : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)

/-- **The response of a plaquette** (RS18 (9.1)–(9.4)): for `V_l = e^{Z_l} U_l`, with the four
link variables at most `a`, the covariant differences `D_μZ_ν(x)`, `D_νZ_μ(x)` at most `b` and
`‖U_p - 1‖ ≤ F`, `‖V_p U_p⋆ - 1‖ ≤ 2b + 4Fa + (e^{4a} - 1 - 4a)`. -/
theorem norm_plaquetteHolonomy_mul_star_sub_one_le (V : LatticeLink X ι → Aˣ)
    (hV : ∀ l, (V l : A) = exp (Z l) * (U l : A)) (p : LatticePlaquette X ι) {a b F : ℝ}
    (ha₁ : ‖Z ⟨p.site, p.dir1⟩‖ ≤ a) (ha₂ : ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ a)
    (ha₃ : ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ a) (ha₄ : ‖Z ⟨p.site, p.dir2⟩‖ ≤ a)
    (hb₁ : ‖(U ⟨p.site, p.dir1⟩ : A) * Z ⟨p.site + e p.dir1, p.dir2⟩ *
      star (U ⟨p.site, p.dir1⟩ : A) - Z ⟨p.site, p.dir2⟩‖ ≤ b)
    (hb₂ : ‖(U ⟨p.site, p.dir2⟩ : A) * Z ⟨p.site + e p.dir2, p.dir1⟩ *
      star (U ⟨p.site, p.dir2⟩ : A) - Z ⟨p.site, p.dir1⟩‖ ≤ b)
    (hF : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ F) :
    ‖((plaquetteHolonomy e V p : Aˣ) : A) * star ((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤
      2 * b + 4 * F * a + (Real.exp (4 * a) - 1 - 4 * a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  -- unitary algebra
  have c₁ : ∀ (u : unitary A) (y : A), star (u : A) * ((u : A) * y) = y := fun u y ↦ by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem u.prop, one_mul]
  have c₂ : ∀ (u : unitary A) (y : A), (u : A) * (star (u : A) * y) = y := fun u y ↦ by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem u.prop, one_mul]
  have hconj : ∀ (u : unitary A) (Y : A), exp ((u : A) * Y * star (u : A)) =
      (u : A) * exp Y * star (u : A) := fun u Y ↦ exp_units_conj (Unitary.toUnits u) Y
  have hnconj : ∀ (u : unitary A) (Y : A), ‖(u : A) * Y * star (u : A)‖ = ‖Y‖ := fun u Y ↦ by
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hinv : ∀ l, (((V l)⁻¹ : Aˣ) : A) = star (U l : A) * exp (-Z l) := fun l ↦ by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hV, mul_assoc, ← mul_assoc (U l : A), Unitary.mul_star_self_of_mem (U l).prop, one_mul,
      ← exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel, exp_zero]
  -- the four links of the plaquette
  have hVp : ((plaquetteHolonomy e V p : Aˣ) : A) =
      exp (Z ⟨p.site, p.dir1⟩) * U ⟨p.site, p.dir1⟩ *
        (exp (Z ⟨p.site + e p.dir1, p.dir2⟩) * U ⟨p.site + e p.dir1, p.dir2⟩) *
        (star (U ⟨p.site + e p.dir2, p.dir1⟩ : A) * exp (-Z ⟨p.site + e p.dir2, p.dir1⟩)) *
        (star (U ⟨p.site, p.dir2⟩ : A) * exp (-Z ⟨p.site, p.dir2⟩)) := by
    simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, hinv, hV]
  have hUp : ((plaquetteHolonomy e U p : unitary A) : A) = U ⟨p.site, p.dir1⟩ *
      U ⟨p.site + e p.dir1, p.dir2⟩ * star (U ⟨p.site + e p.dir2, p.dir1⟩ : A) *
        star (U ⟨p.site, p.dir2⟩ : A) := by
    simp [plaquetteHolonomy, squareHolonomy, ← Unitary.star_eq_inv]
  obtain ⟨P, hP⟩ : ∃ P : unitary A, P = plaquetteHolonomy e U p := ⟨_, rfl⟩
  rw [← hP] at hF hUp ⊢
  revert ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hVp hUp
  generalize U ⟨p.site, p.dir1⟩ = u₁
  generalize U ⟨p.site + e p.dir1, p.dir2⟩ = u₂
  generalize U ⟨p.site + e p.dir2, p.dir1⟩ = u₃
  generalize U ⟨p.site, p.dir2⟩ = u₄
  generalize Z ⟨p.site, p.dir1⟩ = z₁
  generalize Z ⟨p.site + e p.dir1, p.dir2⟩ = z₂
  generalize Z ⟨p.site + e p.dir2, p.dir1⟩ = z₃
  generalize Z ⟨p.site, p.dir2⟩ = z₄
  generalize ((plaquetteHolonomy e V p : Aˣ) : A) = vp
  intro ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hVp hUp
  set P₃ : unitary A := u₁ * u₂ * star u₃ with hP₃
  have hP₃c : (P₃ : A) = u₁ * u₂ * star (u₃ : A) := by simp [hP₃]
  have hPP₃ : (P₃ : A) = P * u₄ := by
    rw [hUp, hP₃c, mul_assoc _ (star (u₄ : A)), Unitary.star_mul_self_of_mem u₄.prop, mul_one]
  -- the four generators
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : A, X₂ = (u₁ : A) * z₂ * star (u₁ : A) := ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : A, X₃ = -((P₃ : A) * z₃ * star (P₃ : A)) := ⟨_, rfl⟩
  obtain ⟨X₄, hX₄⟩ : ∃ X₄ : A, X₄ = -((P : A) * z₄ * star (P : A)) := ⟨_, rfl⟩
  -- (9.1)
  have hprod : vp * star (P : A) = ([z₁, X₂, X₃, X₄].map exp).prod := by
    have h₂ : exp X₂ = (u₁ : A) * exp z₂ * star (u₁ : A) := by rw [hX₂, hconj]
    have h₃ : exp X₃ = (P₃ : A) * exp (-z₃) * star (P₃ : A) := by
      rw [hX₃, ← hconj, mul_neg, neg_mul]
    have h₄ : exp X₄ = (P : A) * exp (-z₄) * star (P : A) := by
      rw [hX₄, ← hconj, mul_neg, neg_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h₂, h₃, h₄, hP₃c, hUp, hVp]
    simp only [star_mul, star_star, mul_assoc, c₁, c₂]
  -- (9.4)
  have hsum : [z₁, X₂, X₃, X₄].sum =
      ((u₁ : A) * z₂ * star (u₁ : A) - z₄) - ((u₄ : A) * z₃ * star (u₄ : A) - z₁) +
        (((u₄ : A) * z₃ * star (u₄ : A) + z₄) -
          (P : A) * ((u₄ : A) * z₃ * star (u₄ : A) + z₄) * star (P : A)) := by
    rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, hX₂,
      hX₃, hX₄, hPP₃]
    simp only [star_mul, mul_add, add_mul, mul_assoc]
    abel
  -- the bounds
  have hY : ‖(u₄ : A) * z₃ * star (u₄ : A) + z₄‖ ≤ 2 * a :=
    (norm_add_le _ _).trans (by rw [hnconj]; linarith)
  have hcomm : ∀ Y : A, ‖Y - (P : A) * Y * star (P : A)‖ ≤ 2 * ‖(P : A) - 1‖ * ‖Y‖ := fun Y ↦ by
    have e₁ : Y - (P : A) * Y * star (P : A) =
        (Y * ((P : A) - 1) - ((P : A) - 1) * Y) * ((star P : unitary A) : A) := by
      rw [Unitary.coe_star, show (Y * ((P : A) - 1) - ((P : A) - 1) * Y) * star (P : A) =
        Y * ((P : A) * star (P : A)) - (P : A) * Y * star (P : A) by noncomm_ring,
        Unitary.mul_star_self_of_mem P.prop, mul_one]
    rw [e₁, CStarRing.norm_mul_coe_unitary]
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul, add_mul]
    exact add_le_add ((norm_mul_le _ _).trans_eq (mul_comm _ _)) (norm_mul_le _ _)
  have hS : ‖[z₁, X₂, X₃, X₄].sum‖ ≤ 2 * b + 4 * F * a := by
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have h₂ := hcomm ((u₄ : A) * z₃ * star (u₄ : A) + z₄)
    have hF0 : 0 ≤ ‖(P : A) - 1‖ := norm_nonneg _
    have hPF := mul_le_mul hF hY (norm_nonneg _) (hF0.trans hF)
    have hD := norm_sub_le ((u₁ : A) * z₂ * star (u₁ : A) - z₄)
      ((u₄ : A) * z₃ * star (u₄ : A) - z₁)
    linarith
  have hσ : ([z₁, X₂, X₃, X₄].map (‖·‖)).sum ≤ 4 * a := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hX₂, hX₃,
      hX₄, norm_neg, hnconj]
    linarith
  have hσ0 : 0 ≤ ([z₁, X₂, X₃, X₄].map (‖·‖)).sum :=
    List.sum_nonneg fun y hy ↦ by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      exact norm_nonneg z
  have hR := norm_prod_exp_sub_one_sub_sum_le [z₁, X₂, X₃, X₄]
  rw [hprod]
  calc ‖([z₁, X₂, X₃, X₄].map exp).prod - 1‖
      = ‖(([z₁, X₂, X₃, X₄].map exp).prod - 1 - [z₁, X₂, X₃, X₄].sum) +
          [z₁, X₂, X₃, X₄].sum‖ := by rw [sub_add_cancel]
    _ ≤ (Real.exp (4 * a) - 1 - 4 * a) + (2 * b + 4 * F * a) :=
        (norm_add_le _ _).trans (add_le_add
          (hR.trans (Real.exp_sub_one_sub_le_of_le hσ0 hσ)) hS)
    _ = 2 * b + 4 * F * a + (Real.exp (4 * a) - 1 - 4 * a) := by ring

/-- **The response of a plaquette, as printed** (RS18 (9.5) in lattice units):
`‖V_p U_p⋆ - 1‖ ≤ 2b + 4Fa + 8a² e^{4a}`. -/
theorem norm_plaquetteHolonomy_mul_star_sub_one_le' (V : LatticeLink X ι → Aˣ)
    (hV : ∀ l, (V l : A) = exp (Z l) * (U l : A)) (p : LatticePlaquette X ι) {a b F : ℝ}
    (ha₁ : ‖Z ⟨p.site, p.dir1⟩‖ ≤ a) (ha₂ : ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ a)
    (ha₃ : ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ a) (ha₄ : ‖Z ⟨p.site, p.dir2⟩‖ ≤ a)
    (hb₁ : ‖(U ⟨p.site, p.dir1⟩ : A) * Z ⟨p.site + e p.dir1, p.dir2⟩ *
      star (U ⟨p.site, p.dir1⟩ : A) - Z ⟨p.site, p.dir2⟩‖ ≤ b)
    (hb₂ : ‖(U ⟨p.site, p.dir2⟩ : A) * Z ⟨p.site + e p.dir2, p.dir1⟩ *
      star (U ⟨p.site, p.dir2⟩ : A) - Z ⟨p.site, p.dir1⟩‖ ≤ b)
    (hF : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ F) :
    ‖((plaquetteHolonomy e V p : Aˣ) : A) * star ((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤
      2 * b + 4 * F * a + 8 * a ^ 2 * Real.exp (4 * a) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans ha₁
  refine (norm_plaquetteHolonomy_mul_star_sub_one_le e U Z V hV p ha₁ ha₂ ha₃ ha₄ hb₁ hb₂
    hF).trans ?_
  have := Real.exp_sub_one_sub_le_sq_mul_exp (by positivity : 0 ≤ 4 * a)
  nlinarith

/-- **The response of a plaquette at the lattice spacing `η`** (RS18 (9.5)): if the link
variables are at most `η a`, the covariant differences at most `η² b` and `‖U_p - 1‖ ≤ η² F`, then
`η⁻² ‖V_p U_p⋆ - 1‖ ≤ 2b + 4ηFa + 8a² e^{4ηa}`. -/
theorem norm_plaquetteHolonomy_mul_star_sub_one_le_of_scale (V : LatticeLink X ι → Aˣ)
    (hV : ∀ l, (V l : A) = exp (Z l) * (U l : A)) (p : LatticePlaquette X ι) {η a b F : ℝ}
    (hη : 0 < η)
    (ha₁ : ‖Z ⟨p.site, p.dir1⟩‖ ≤ η * a) (ha₂ : ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ η * a)
    (ha₃ : ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ η * a) (ha₄ : ‖Z ⟨p.site, p.dir2⟩‖ ≤ η * a)
    (hb₁ : ‖(U ⟨p.site, p.dir1⟩ : A) * Z ⟨p.site + e p.dir1, p.dir2⟩ *
      star (U ⟨p.site, p.dir1⟩ : A) - Z ⟨p.site, p.dir2⟩‖ ≤ η ^ 2 * b)
    (hb₂ : ‖(U ⟨p.site, p.dir2⟩ : A) * Z ⟨p.site + e p.dir2, p.dir1⟩ *
      star (U ⟨p.site, p.dir2⟩ : A) - Z ⟨p.site, p.dir1⟩‖ ≤ η ^ 2 * b)
    (hF : ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ η ^ 2 * F) :
    η⁻¹ ^ 2 *
        ‖((plaquetteHolonomy e V p : Aˣ) : A) * star ((plaquetteHolonomy e U p : unitary A) : A) -
          1‖ ≤
      2 * b + 4 * η * F * a + 8 * a ^ 2 * Real.exp (4 * η * a) := by
  have h := norm_plaquetteHolonomy_mul_star_sub_one_le' e U Z V hV p ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hF
  rw [show 4 * (η * a) = 4 * η * a by ring] at h
  calc η⁻¹ ^ 2 *
        ‖((plaquetteHolonomy e V p : Aˣ) : A) * star ((plaquetteHolonomy e U p : unitary A) : A) -
          1‖
      ≤ η⁻¹ ^ 2 * (2 * (η ^ 2 * b) + 4 * (η ^ 2 * F) * (η * a) +
          8 * (η * a) ^ 2 * Real.exp (4 * η * a)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (η⁻¹ * η) ^ 2 * (2 * b + 4 * η * F * a + 8 * a ^ 2 * Real.exp (4 * η * a)) := by ring
    _ = 2 * b + 4 * η * F * a + 8 * a ^ 2 * Real.exp (4 * η * a) := by
        rw [inv_mul_cancel₀ hη.ne', one_pow, one_mul]

end Response

end LatticeGauge
