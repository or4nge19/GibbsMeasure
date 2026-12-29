/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ReducedField
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.Seminorm.FixedPoint

/-!
# The second contraction in the strong response norm

YM3/YM3_main.tex @5d883a6, I-87-36 and the fixed-point argument, L26634–26670.
The norm is the existing `ResponseMaps.responseNorm` on the existing field space.
The unweighted quantitative hypotheses give existence, uniqueness and I-87-38
in every admissible datum subball, including the printed ball. The quadratic
constraint bound is the one in I-88-110, L33173–33179; the exponential radius
substitutions are proved separately. The hypotheses must be discharged at the
localized source maps before asserting a source-data domain. Holomorphy and
weighted estimates are not asserted here.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- The four smallness estimates furnished by the printed constraint radius
`ε₃ = c_W / b` (I-86-46, YM3 L26305–26312). -/
theorem responseRadius_estimates {c₄ C₂ C₃ ρ₁ e b : ℝ} (hc₄ : 0 < c₄)
    (hC₂ : 1 ≤ C₂) (hC₃ : 1 ≤ C₃) (hρ₁ : 0 < ρ₁) (he : 1 ≤ e) (hb : 1 ≤ b)
    {ε : ℝ} (hε : ε = responseRadius c₄ C₂ C₃ ρ₁ e / b) :
    0 < ε ∧ 8 * ε ≤ c₄ ∧ 32 * C₂ * b * ε ≤ 1 ∧
      32 * C₃ * b * ε ≤ 1 ∧ 8 * ε ≤ ρ₁ := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hC₂0 : 0 < C₂ := zero_lt_one.trans_le hC₂
  have hC₃0 : 0 < C₃ := zero_lt_one.trans_le hC₃
  set cW := responseRadius c₄ C₂ C₃ ρ₁ e
  have hcW : 0 < cW := responseRadius_pos hc₄ hC₂0 hC₃0 hρ₁ he0
  have hεW : ε ≤ cW := by rw [hε]; exact div_le_self hcW.le hb
  have hc : cW ≤ c₄ / 8 := min_le_left _ _
  have hρ : cW ≤ ρ₁ / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hprod (C : ℝ) (hC : 0 < C) (hCW : cW ≤ 1 / (32 * C * e)) :
      32 * C * b * ε ≤ 1 := by
    have hCW' := (le_div_iff₀ (show 0 < 32 * C * e by positivity)).1 hCW
    calc 32 * C * b * ε = 32 * C * cW := by rw [hε]; field_simp
      _ ≤ cW * (32 * C * e) := by nlinarith [mul_nonneg hcW.le (sub_nonneg.mpr he)]
      _ ≤ 1 := hCW'
  refine ⟨by rw [hε]; exact div_pos hcW hb0, by linarith,
    hprod C₂ hC₂0 ((min_le_right _ _).trans (min_le_left _ _)),
    hprod C₃ hC₃0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    by linarith⟩

/-- Scaling the propagator bound by `t ≥ 1` scales an admissible datum radius
by `t⁻⁴`. This is the radius arithmetic used in I-88-110 (YM3 L33154–33164). -/
theorem responseDatumRadius_rescale {cW CW b t r : ℝ} (hcW : 0 ≤ cW)
    (ht : 1 ≤ t)
    (hr : r ≤ min (cW / (4 * b ^ 2)) (1 / (8 * CW * b ^ 4))) :
    r / t ^ 4 ≤ min (cW / (4 * (b * t) ^ 2)) (1 / (8 * CW * (b * t) ^ 4)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht24 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
  by_cases hb : b = 0
  · have hr0 : r ≤ 0 := by simpa [hb] using hr
    simpa [hb] using div_nonpos_of_nonpos_of_nonneg hr0 (le_of_lt (pow_pos ht0 4))
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hbt2 : 0 < (b * t) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hb ht0.ne')
  refine le_min ?_ ?_
  · calc r / t ^ 4 ≤ (cW / (4 * b ^ 2)) / t ^ 4 :=
        div_le_div_of_nonneg_right (hr.trans (min_le_left _ _)) (by positivity)
      _ = cW / (4 * b ^ 2 * t ^ 4) := div_div _ _ _
      _ ≤ cW / (4 * (b * t) ^ 2) :=
        div_le_div_of_nonneg_left hcW (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_left ht24 (by positivity : 0 ≤ 4 * b ^ 2)])
  · calc r / t ^ 4 ≤ (1 / (8 * CW * b ^ 4)) / t ^ 4 :=
        div_le_div_of_nonneg_right (hr.trans (min_le_right _ _)) (by positivity)
      _ = 1 / (8 * CW * (b * t) ^ 4) := by rw [div_div, mul_pow]; ring

/-- **The radius substitutions of I-88-110** (YM3 L32489, L33154–33164):
`b = b_D exp(8κ)`, datum radius `r exp(-32κ)`, field ball `r b_D exp(-24κ)`
and constraint ball `c_W / b²`. This is arithmetic, not source-map existence. -/
theorem decoupled_responseRadii {cW CW b r κ : ℝ} (hcW : 0 ≤ cW)
    (hκ : 0 ≤ κ)
    (hr : r ≤ min (cW / (4 * b ^ 2)) (1 / (8 * CW * b ^ 4))) :
    r * Real.exp (-(32 * κ)) ≤
        min (cW / (4 * (b * Real.exp (8 * κ)) ^ 2))
          (1 / (8 * CW * (b * Real.exp (8 * κ)) ^ 4)) ∧
      (b * Real.exp (8 * κ)) * (r * Real.exp (-(32 * κ))) =
        r * b * Real.exp (-(24 * κ)) ∧
      cW / (b * Real.exp (8 * κ)) / (b * Real.exp (8 * κ)) =
        cW / (b * Real.exp (8 * κ)) ^ 2 := by
  have ht : 1 ≤ Real.exp (8 * κ) := Real.one_le_exp_iff.2 (by positivity)
  have ht4 : Real.exp (8 * κ) ^ 4 = Real.exp (32 * κ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ht4, Real.exp_neg, div_eq_mul_inv] using
      responseDatumRadius_rescale hcW ht hr
  · calc (b * Real.exp (8 * κ)) * (r * Real.exp (-(32 * κ))) =
        r * b * (Real.exp (8 * κ) * Real.exp (-(32 * κ))) := by ring
      _ = r * b * Real.exp (-(24 * κ)) := by
        rw [← Real.exp_add]
        congr 2
        ring
  · rw [div_div, pow_two]

namespace ResponseMaps

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Fintype β] [Fintype ρ]
  [Finite τ] (M : ResponseMaps n β ρ τ) (O : PropagatorOperators n β ρ)
  (hξ : ∀ y, 0 ≤ M.topSpacing y)
  (hpos : ∀ z, 0 < M.topSpacing (M.bondTop z))
  {ε b C r : ℝ} (hε : 0 < ε) (hb : 1 ≤ b) (hC : 0 ≤ C) (hr : 0 ≤ r)
  (hrε : 2 * b * r ≤ ε / 2) (hrC : 8 * C * b ^ 4 * r ≤ 1)
  (hK : ∀ X, M.responseNorm (O.datumLift X) ≤ b * ‖X‖)
  (hG : ∀ f, M.responseNorm (O.propagator f) ≤ b * M.sharpNorm f)
  (hD : ∀ A, M.supNorm A ≤ ε → M.constraintCorrectionDefined O.lift (ε / b) A)
  (hW0 : M.reducedField O.lift O.rowOperator (ε / b) 0 = 0)
  (hW : ∀ a < ε, ∀ A₁ A₂, M.responseNorm A₁ ≤ a → M.responseNorm A₂ ≤ a →
    M.sharpNorm (M.reducedField O.lift O.rowOperator (ε / b) A₁ -
      M.reducedField O.lift O.rowOperator (ε / b) A₂) ≤
        2 * C * b ^ 2 * a * M.responseNorm (A₁ - A₂))

local notation "W" => M.reducedField O.lift O.rowOperator (ε / b)

omit [Finite τ] in
/-- On its domain, the canonical triple satisfies the equations and the prescribed balls. -/
theorem isDecoupledTriple_decoupledTriple {rX rA : ℝ} {B : ρ → tracelessSubmodule n}
    (h : M.decoupledResponseDefined O rX rA B) :
    M.IsDecoupledTriple O rX rA B (M.decoupledTriple O rX rA B) := by
  rw [decoupledTriple, dite_eq_left h]
  exact h.exists.choose_spec

omit [Finite τ] in
/-- Every solution in the prescribed balls is the canonical triple. -/
theorem eq_decoupledTriple {rX rA : ℝ} {B : ρ → tracelessSubmodule n}
    (h : M.decoupledResponseDefined O rX rA B)
    {t : (ρ → tracelessSubmodule n) × (β → tracelessSubmodule n) × (β → tracelessSubmodule n)}
    (ht : M.IsDecoupledTriple O rX rA B t) : t = M.decoupledTriple O rX rA B :=
  h.unique ht (M.isDecoupledTriple_decoupledTriple O h)

include hξ hb hC hrε hε hK hG hW0 hW in
/-- The refined quadratic image estimate in I-87-36 at `w = 1`
(YM3 L26643–26648), before substituting the ball radii. -/
theorem responsePicard_quadratic_le {B : ρ → tracelessSubmodule n} (hB : ‖B‖ ≤ r)
    {A : β → tracelessSubmodule n} (hA : M.responseNorm A ≤ b * r) :
    M.responseNorm (-O.propagator (W (O.datumLift B + A))) ≤
      2 * C * b ^ 3 * (b * ‖B‖ + M.responseNorm A) ^ 2 := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have harg0 := M.responseNorm_nonneg hξ (O.datumLift B + A)
  have hA0 := M.responseNorm_nonneg hξ A
  have harg : M.responseNorm (O.datumLift B + A) ≤ b * ‖B‖ + M.responseNorm A :=
    (M.responseNorm_add_le hξ _ _).trans (add_le_add (hK B) le_rfl)
  have hargs : M.responseNorm (O.datumLift B + A) < ε := by
    have hKB := mul_le_mul_of_nonneg_left hB hb0
    linarith
  have h := hW (M.responseNorm (O.datumLift B + A)) hargs (O.datumLift B + A) 0
    le_rfl (by rw [responseNorm_zero]; exact harg0)
  rw [hW0, sub_zero, sub_zero] at h
  rw [responseNorm_neg]
  calc M.responseNorm (O.propagator (W (O.datumLift B + A)))
      ≤ b * M.sharpNorm (W (O.datumLift B + A)) := hG _
    _ ≤ b * (2 * C * b ^ 2 * M.responseNorm (O.datumLift B + A) *
        M.responseNorm (O.datumLift B + A)) := mul_le_mul_of_nonneg_left h hb0
    _ = 2 * C * b ^ 3 * M.responseNorm (O.datumLift B + A) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ harg0 harg 2) (by positivity)

include hξ hb hC hr hrε hrC hε hK hG hW0 hW in
/-- The image bound, invariant ball and contraction inequality of I-87-36 at `w = 1`
(YM3 L26643–26654), from the reduced-field estimate:
the second Picard map preserves the strong ball and contracts it by at most `1/2`.
Its image has the printed quadratic bound `8 C b⁵ r²`. -/
theorem responsePicard_bounds {B : ρ → tracelessSubmodule n} (hB : ‖B‖ ≤ r) :
    (∀ A, M.responseNorm A ≤ b * r →
      M.responseNorm (O.datumLift B + A) ≤ 2 * b * r) ∧
    (∀ A, M.responseNorm A ≤ b * r →
      M.responseNorm (-O.propagator (W (O.datumLift B + A))) ≤ 8 * C * b ^ 5 * r ^ 2) ∧
    8 * C * b ^ 5 * r ^ 2 ≤ b * r ∧
    ∀ A₁ A₂, M.responseNorm A₁ ≤ b * r → M.responseNorm A₂ ≤ b * r →
      M.responseNorm (-O.propagator (W (O.datumLift B + A₁)) -
        -O.propagator (W (O.datumLift B + A₂))) ≤
          1 / 2 * M.responseNorm (A₁ - A₂) := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have ha : 2 * b * r < ε := lt_of_le_of_lt hrε (by linarith)
  have harg (A : β → tracelessSubmodule n) (hA : M.responseNorm A ≤ b * r) :
      M.responseNorm (O.datumLift B + A) ≤ 2 * b * r := by
    have hKB := (hK B).trans (mul_le_mul_of_nonneg_left hB hb0)
    exact (M.responseNorm_add_le hξ _ _).trans (by linarith)
  refine ⟨harg, fun A hA ↦ ?_, ?_, fun A₁ A₂ hA₁ hA₂ ↦ ?_⟩
  · have harg0 := M.responseNorm_nonneg hξ (O.datumLift B + A)
    have h := hW (2 * b * r) ha (O.datumLift B + A) 0 (harg A hA)
      (by rw [responseNorm_zero]; positivity)
    rw [hW0, sub_zero, sub_zero] at h
    rw [responseNorm_neg]
    calc M.responseNorm (O.propagator (W (O.datumLift B + A)))
        ≤ b * M.sharpNorm (W (O.datumLift B + A)) := hG _
      _ ≤ b * (2 * C * b ^ 2 * (2 * b * r) * M.responseNorm (O.datumLift B + A)) :=
        mul_le_mul_of_nonneg_left h hb0
      _ ≤ b * (2 * C * b ^ 2 * (2 * b * r) * (2 * b * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (harg A hA) (by positivity)) hb0
      _ = _ := by ring
  · calc 8 * C * b ^ 5 * r ^ 2 = (8 * C * b ^ 4 * r) * (b * r) := by ring
      _ ≤ 1 * (b * r) := mul_le_mul_of_nonneg_right hrC (by positivity)
      _ = b * r := one_mul _
  · have h := hW (2 * b * r) ha (O.datumLift B + A₁) (O.datumLift B + A₂)
      (harg A₁ hA₁) (harg A₂ hA₂)
    rw [add_sub_add_left_eq_sub] at h
    have he : -O.propagator (W (O.datumLift B + A₁)) -
        -O.propagator (W (O.datumLift B + A₂)) =
      -O.propagator (W (O.datumLift B + A₁) - W (O.datumLift B + A₂)) := by
        rw [map_sub]; abel
    rw [he, responseNorm_neg]
    calc M.responseNorm (O.propagator (W (O.datumLift B + A₁) - W (O.datumLift B + A₂)))
        ≤ b * M.sharpNorm (W (O.datumLift B + A₁) - W (O.datumLift B + A₂)) := hG _
      _ ≤ b * (2 * C * b ^ 2 * (2 * b * r) * M.responseNorm (A₁ - A₂)) :=
        mul_le_mul_of_nonneg_left h hb0
      _ = (4 * C * b ^ 4 * r) * M.responseNorm (A₁ - A₂) := by ring
      _ ≤ 1 / 2 * M.responseNorm (A₁ - A₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (M.responseNorm_nonneg hξ _)

include hξ hpos hε hb hC hr hrε hrC hK hG hD hW0 hW in
/-- Banach's theorem in the source strong norm, followed by the unique constraint
correction, gives exactly one existing `IsDecoupledTriple` in the printed ball shape
(YM3 L26656–26668). This is a criterion; the reduced-field and constraint premises
must be proved at the maps to which it is applied. -/
theorem decoupledResponseDefined_of_estimates {B : ρ → tracelessSubmodule n} (hB : ‖B‖ ≤ r) :
    M.decoupledResponseDefined O (ε / b) (b * r) B := by
  have key := M.responsePicard_bounds O hξ hε hb hC hr hrε hrC hK hG hW0 hW hB
  let f := fun A ↦ -O.propagator (W (O.datumLift B + A))
  have hex : ∃! A, M.responseNorm A ≤ b * r ∧ f A = A := by
    let p : Seminorm ℂ (β → tracelessSubmodule n) :=
      Seminorm.of M.responseNorm (M.responseNorm_add_le hξ) M.responseNorm_smul
    exact p.existsUnique_fixedPoint_closedBall
      (fun A hA ↦ (M.responseNorm_eq_zero_iff hξ hpos).1 hA)
      (mul_nonneg (zero_le_one.trans hb) hr)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (fun A hA ↦ (key.2.1 A hA).trans key.2.2.1)
      (fun A B hA hB ↦ key.2.2.2 A B hA hB)
  obtain ⟨A, ⟨hA, hfix⟩, huniq⟩ := hex
  have hdom (A' : β → tracelessSubmodule n) (hA' : M.responseNorm A' ≤ b * r) :
      M.constraintCorrectionDefined O.lift (ε / b) (O.datumLift B + A') := by
    refine hD _ ((M.supNorm_le_responseNorm _).trans ((key.1 A' hA').trans ?_))
    linarith
  have hX := M.isConstraintCorrection_constraintCorrection (hdom A hA)
  refine ⟨(M.constraintCorrection O.lift (ε / b) (O.datumLift B + A), A,
    O.datumLift B + A - O.lift (M.constraintCorrection O.lift (ε / b) (O.datumLift B + A))),
    ⟨hX.1, hA, hX.2, ?_, rfl⟩, ?_⟩
  · change A + O.propagator (W (O.datumLift B + A)) = 0
    exact eq_neg_iff_add_eq_zero.1 hfix.symm
  · rintro ⟨X', A', R'⟩ ⟨hX', hA', heX', heA', heR'⟩
    have heA : A' = A := huniq A' ⟨hA', (eq_neg_of_add_eq_zero_left heA').symm⟩
    subst A'
    have heX : X' = M.constraintCorrection O.lift (ε / b) (O.datumLift B + A) :=
      M.eq_constraintCorrection (hdom A hA) ⟨hX', heX'⟩
    exact Prod.ext heX (Prod.ext rfl (heR'.trans (by rw [heX])))

include hξ hpos hε hb hC hr hrε hrC hK hG hD hW0 hW in
/-- The nested strong balls have the same solution (YM3 L26656–26668), giving
the two printed bounds for `A₀` and the response bound of I-87-38. The premise
on `𝓛` is the already proved strong first-difference estimate at zero. -/
theorem decoupledResponse_bounds_of_estimates
    (hL : ∀ A, M.supNorm A ≤ ε →
      M.responseNorm (M.responseMap O.lift (ε / b) A) ≤ 2 * M.responseNorm A)
    {B : ρ → tracelessSubmodule n} (hB : ‖B‖ ≤ r) :
    M.decoupledResponseDefined O (ε / b) (b * r) B ∧
      M.responseNorm (M.decoupledTriple O (ε / b) (b * r) B).2.1 ≤
        8 * C * b ^ 5 * ‖B‖ ^ 2 ∧
      8 * C * b ^ 5 * ‖B‖ ^ 2 ≤ b * ‖B‖ ∧
      M.responseNorm (M.decoupledTriple O (ε / b) (b * r) B).2.1 ≤ b * ‖B‖ ∧
      M.responseNorm (M.decoupledResponse O (ε / b) (b * r) B) ≤ 4 * b * ‖B‖ := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hrε' : 2 * b * ‖B‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans hrε
  have hrC' : 8 * C * b ^ 4 * ‖B‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans hrC
  have hbig := M.decoupledResponseDefined_of_estimates O hξ hpos hε hb hC hr hrε hrC
    hK hG hD hW0 hW hB
  have hsmall := M.decoupledResponseDefined_of_estimates O hξ hpos hε hb hC (norm_nonneg B)
    hrε' hrC' hK hG hD hW0 hW (le_refl ‖B‖)
  let t := M.decoupledTriple O (ε / b) (b * ‖B‖) B
  have ht := M.isDecoupledTriple_decoupledTriple O hsmall
  have hteq : t = M.decoupledTriple O (ε / b) (b * r) B :=
    M.eq_decoupledTriple O hbig
      ⟨ht.1, ht.2.1.trans (mul_le_mul_of_nonneg_left hB hb0), ht.2.2⟩
  have key := M.responsePicard_bounds O hξ hε hb hC (norm_nonneg B) hrε' hrC'
    hK hG hW0 hW (le_refl ‖B‖)
  have hAeq : t.2.1 = -O.propagator (W (O.datumLift B + t.2.1)) :=
    eq_neg_of_add_eq_zero_left ht.2.2.2.1
  have hAquad : M.responseNorm t.2.1 ≤ 8 * C * b ^ 5 * ‖B‖ ^ 2 := by
    calc M.responseNorm t.2.1 =
        M.responseNorm (-O.propagator (W (O.datumLift B + t.2.1))) := congrArg M.responseNorm hAeq
      _ ≤ _ := key.2.1 t.2.1 ht.2.1
  have harg := key.1 t.2.1 ht.2.1
  have hargs : M.supNorm (O.datumLift B + t.2.1) ≤ ε :=
    (M.supNorm_le_responseNorm _).trans (harg.trans (by linarith))
  have hXeq : t.1 = M.constraintCorrection O.lift (ε / b) (O.datumLift B + t.2.1) :=
    M.eq_constraintCorrection (hD _ hargs) ⟨ht.1, ht.2.2.1⟩
  have hReq : t.2.2 = M.responseMap O.lift (ε / b) (O.datumLift B + t.2.1) :=
    ht.2.2.2.2.trans (by rw [responseMap, hXeq])
  have hR : M.responseNorm t.2.2 ≤ 4 * b * ‖B‖ := by
    rw [hReq]
    exact ((hL _ hargs).trans (mul_le_mul_of_nonneg_left harg (by norm_num))).trans_eq (by ring)
  rw [hteq] at hAquad hR
  have hAlin : M.responseNorm (M.decoupledTriple O (ε / b) (b * r) B).2.1 ≤ b * ‖B‖ := by
    rw [← hteq]
    exact ht.2.1
  exact ⟨hbig, hAquad, key.2.2.1, hAlin, hR⟩

end ResponseMaps

namespace ResponseMaps

variable {n β ρ τ : Type*} [Fintype n] [DecidableEq n] [Fintype β] [Fintype ρ]
  [Finite τ] (M : ResponseMaps n β ρ τ) (O : PropagatorOperators n β ρ)
  (hξ : ∀ y, 0 ≤ M.topSpacing y) (hβw : ∀ x, M.bondWeight x ≠ 0)
  (hρw : ∀ c, M.rowWeight c ≠ 0)
  {b C₂ C₃ c₄ : ℝ} (hb : 1 ≤ b) (hC₂ : 1 ≤ C₂) (hC₃ : 1 ≤ C₃) (hc₄ : 0 < c₄)
  (hCbd : ∀ A, M.supNorm A < c₄ → ‖M.meanRemainder A‖ ≤ C₂ * M.supNorm A ^ 2)
  (hClip : ∀ r ≤ c₄ / 4, ∀ A₁ A₂, M.supNorm A₁ ≤ r → M.supNorm A₂ ≤ r →
    ‖M.meanRemainder A₁ - M.meanRemainder A₂‖ ≤ 4 * C₂ * r * M.supNorm (A₁ - A₂))
  (hH : ∀ X, M.responseNorm (O.lift X) ≤ b * ‖X‖)
  (hCd : DifferentiableOn ℂ M.meanRemainder {A | M.supNorm A < c₄})
  (hCT : ∀ A₁ A₂, M.supNorm A₁ ≤ c₄ / 2 → M.supNorm A₂ ≤ c₄ / 2 → ∀ X,
    M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight
        (fderiv ℂ M.meanRemainder A₁).toLinearMap X -
      pairingTranspose M.bondWeight M.rowWeight (fderiv ℂ M.meanRemainder A₂).toLinearMap X) ≤
      C₃ * M.supNorm (A₁ - A₂) * ‖X‖)
  (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight O.lift f‖ ≤ 8 * b * M.sharpNorm f)
  {cflat Cᵥ ρ₁ e : ℝ} (hcflat : 1 ≤ cflat) (hCᵥ : 1 ≤ Cᵥ)
  (hρ₁ : 0 < ρ₁) (he : 1 ≤ e)
  (hpos : ∀ z, 0 < M.topSpacing (M.bondTop z))
  (hS : ∀ X, ‖(O.rowOperator - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ))) X‖ ≤
    2 * b * ‖X‖)
  (hQ : ∀ A, ‖M.mean A‖ ≤ cflat * M.supNorm A)
  (hQT : ∀ X, M.sharpNorm (pairingTranspose M.bondWeight M.rowWeight M.mean X) ≤ cflat * ‖X‖)
  (hV0 : M.actionRemainder 0 = 0)
  (hVbd : ∀ A, M.supNorm A ≤ ρ₁ →
    M.sharpNorm (M.actionRemainder A) ≤ Cᵥ * M.supNorm A * M.responseNorm A)
  (hVlip : ∀ r ≤ ρ₁ / 4, ∀ A₁ A₂, M.responseNorm A₁ ≤ r → M.responseNorm A₂ ≤ r →
    M.sharpNorm (M.actionRemainder A₁ - M.actionRemainder A₂) ≤
      4 * Cᵥ * r * M.responseNorm (A₁ - A₂))
  (hK : ∀ X, M.responseNorm (O.datumLift X) ≤ b * ‖X‖)
  (hG : ∀ f, M.responseNorm (O.propagator f) ≤ b * M.sharpNorm f)
  (hJ : M.sharpNorm M.current ≤ 1)

include hξ hβw hρw hb hC₂ hC₃ hc₄ hCbd hClip hH hCd hCT hHT hcflat hCᵥ hρ₁ he hpos
  hS hQ hQT hV0 hVbd hVlip hK hG hJ in
/-- **Existence, uniqueness and pointwise-bound leaves of I-87-35 at `w = 1`**,
in the printed ball shape
(YM3 L26374–26387), under the unweighted consequences of (i)–(iii) and I-86-50.
The constants and constraint radius are I-86-46; the datum ball may be any
nonnegative subradius of the printed datum radius. This is an abstract implication;
applying it to the localized source maps requires proofs of these premises.
The quadratic constraint bound is the leaf of I-88-110 at YM3 L33173–33179.
Holomorphy and weighted clauses are separate conclusions. -/
theorem decoupledResponse_of_unweighted_hypotheses {cW CW ε₃ εB : ℝ}
    (hcW : cW = responseRadius c₄ C₂ C₃ ρ₁ e)
    (hCW : CW = reducedFieldConstant cflat C₂ C₃ Cᵥ cW e)
    (hε₃ : ε₃ = cW / b)
    (hεB : εB ≤ min (cW / (4 * b ^ 2)) (1 / (8 * CW * b ^ 4)))
    {B : ρ → tracelessSubmodule n} (hB : ‖B‖ ≤ εB) :
    M.decoupledResponseDefined O (ε₃ / b) (b * εB) B ∧
      M.responseNorm (M.decoupledTriple O (ε₃ / b) (b * εB) B).2.1 ≤
        8 * CW * b ^ 5 * ‖B‖ ^ 2 ∧
      8 * CW * b ^ 5 * ‖B‖ ^ 2 ≤ b * ‖B‖ ∧
      M.responseNorm (M.decoupledTriple O (ε₃ / b) (b * εB) B).2.1 ≤ b * ‖B‖ ∧
      M.responseNorm (M.decoupledResponse O (ε₃ / b) (b * εB) B) ≤ 4 * b * ‖B‖ ∧
      ‖(M.decoupledTriple O (ε₃ / b) (b * εB) B).1‖ ≤ 16 * C₂ * b ^ 2 * ‖B‖ ^ 2 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hC₂0 : 0 ≤ C₂ := zero_le_one.trans hC₂
  have hC₃0 : 0 ≤ C₃ := zero_le_one.trans hC₃
  have hCᵥ0 : 0 < Cᵥ := zero_lt_one.trans_le hCᵥ
  have hcflat0 : 0 ≤ cflat := zero_le_one.trans hcflat
  have he0 : 0 < e := zero_lt_one.trans_le he
  have hcW0 : 0 < cW := by
    rw [hcW]
    exact responseRadius_pos hc₄ (zero_lt_one.trans_le hC₂) (zero_lt_one.trans_le hC₃) hρ₁ he0
  have hCW0 : 0 < CW := by rw [hCW]; unfold reducedFieldConstant; positivity
  have hεeq : ε₃ = responseRadius c₄ C₂ C₃ ρ₁ e / b := by rw [hε₃, hcW]
  obtain ⟨hεpos, hεc, hεC, hε3, hερ⟩ :=
    responseRadius_estimates hc₄ hC₂ hC₃ hρ₁ he hb hεeq
  have hεB0 : 0 ≤ εB := (norm_nonneg B).trans hB
  have hrε : 2 * b * εB ≤ ε₃ / 2 := by
    have hbound : εB * (4 * b ^ 2) ≤ cW :=
      (le_div_iff₀ (by positivity)).1 (hεB.trans (min_le_left _ _))
    rw [hε₃]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (le_div_iff₀ hb0).2
    nlinarith only [hbound]
  have hrC : 8 * CW * b ^ 4 * εB ≤ 1 := by
    have hbound : εB * (8 * CW * b ^ 4) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hεB.trans (min_le_right _ _))
    linarith
  have hD : ∀ A, M.supNorm A ≤ ε₃ → M.constraintCorrectionDefined O.lift (ε₃ / b) A :=
    fun A hA ↦ M.constraintCorrectionDefined_of_supNorm_le hξ hb hC₂0 hc₄ hCbd hClip hH
      hεpos.le hεc hεC hA
  have hW0 := M.reducedField_zero hξ hb hC₂0 hc₄ hCbd hClip hH hεc hεC hεpos hV0 O.rowOperator
  have hW : ∀ a < ε₃, ∀ A₁ A₂, M.responseNorm A₁ ≤ a → M.responseNorm A₂ ≤ a →
      M.sharpNorm (M.reducedField O.lift O.rowOperator (ε₃ / b) A₁ -
        M.reducedField O.lift O.rowOperator (ε₃ / b) A₂) ≤
          2 * CW * b ^ 2 * a * M.responseNorm (A₁ - A₂) := by
    intro a ha A₁ A₂ h₁ h₂
    have ha0 : 0 ≤ a := (M.responseNorm_nonneg hξ A₁).trans h₁
    have hfactor : 1 + M.sharpNorm M.current * b ≤ 2 * b := by
      nlinarith [mul_le_mul_of_nonneg_right hJ hb0.le]
    have h := M.sharpNorm_reducedField_sub_le hξ hβw hρw hb hC₂0 hC₃0 hc₄ hCbd hClip hH
      hCd hCT hHT hεpos.le hεc hεC hε3 ha hS hQ hQT hCᵥ0.le hVbd hVlip
      (by linarith) h₁ h₂ hcW0 he hε₃ hcflat
    rw [← hCW] at h
    refine h.trans ?_
    calc CW * b * (1 + M.sharpNorm M.current * b) * a * M.responseNorm (A₁ - A₂)
        ≤ CW * b * (2 * b) * a * M.responseNorm (A₁ - A₂) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor (by positivity)) ha0)
            (M.responseNorm_nonneg hξ _)
      _ = _ := by ring
  have hL : ∀ A, M.supNorm A ≤ ε₃ →
      M.responseNorm (M.responseMap O.lift (ε₃ / b) A) ≤ 2 * M.responseNorm A :=
    fun A hA ↦ M.responseNorm_responseMap_le hξ hb hC₂0 hc₄ hCbd hClip hH
      hεpos.le hεc hεC hA
  have hres := M.decoupledResponse_bounds_of_estimates O hξ hpos hεpos hb hCW0.le hεB0 hrε hrC
    hK hG hD hW0 hW hL hB
  let t := M.decoupledTriple O (ε₃ / b) (b * εB) B
  have ht := M.isDecoupledTriple_decoupledTriple O hres.1
  have harg : M.responseNorm (O.datumLift B + t.2.1) ≤ 2 * b * ‖B‖ := by
    have h := M.responseNorm_add_le hξ (O.datumLift B) t.2.1
    linarith [hK B, hres.2.2.2.1]
  have hargs : M.supNorm (O.datumLift B + t.2.1) ≤ ε₃ := by
    have hbr := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * b)
    exact (M.supNorm_le_responseNorm _).trans (harg.trans (by linarith))
  have hXeq : t.1 = M.constraintCorrection O.lift (ε₃ / b) (O.datumLift B + t.2.1) :=
    M.eq_constraintCorrection (hD _ hargs) ⟨ht.1, ht.2.2.1⟩
  have hX : ‖t.1‖ ≤ 16 * C₂ * b ^ 2 * ‖B‖ ^ 2 := by
    rw [hXeq]
    calc ‖M.constraintCorrection O.lift (ε₃ / b) (O.datumLift B + t.2.1)‖
        ≤ 4 * C₂ * M.supNorm (O.datumLift B + t.2.1) ^ 2 :=
          M.norm_constraintCorrection_le hξ hb hC₂0 hc₄ hCbd hClip hH hεpos.le hεc hεC hargs
      _ ≤ 4 * C₂ * (2 * b * ‖B‖) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (M.supNorm_nonneg hξ _) ((M.supNorm_le_responseNorm _).trans harg) 2)
        (by positivity)
      _ = _ := by ring
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2, hX⟩

end ResponseMaps

end LatticeGauge.LargeField
