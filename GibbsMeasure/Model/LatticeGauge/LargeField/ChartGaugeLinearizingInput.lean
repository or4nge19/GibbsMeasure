/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeConstraintLinear
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionClassRegular
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChange

/-!
# The input of the linearising change at the composite `u₁ u′`

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, Sect. D–E ((1.90)–(1.92), (1.113)–(1.121), PDF pp. 91–96), with
CMP 98 (1985), 17, §F, (166)–(167), (208), (212)–(214) and Proposition 8.

* `exists_regular_expGaugeC`: a small generator gives a regular gauge function (CMP 98
  (176)–(177)) that the logarithm inverts.
* `exists_norm_localLog_levelGaugeAverage_expGaugeC_mul_sub_le_of_norm_le`,
  `exists_analyticAt_localLog_levelGaugeAverage_expGaugeC_mul`: **the print's constraint on the
  scaled ball**: `F_text(λ) = −i log ((R₀ e^{iλ} u₁)‾ʲ ((R₀ u₁)‾ʲ)⁻¹)` satisfies
  `‖F_text(λ) − Q′λ‖ ≤ C ‖λ‖ (‖λ‖ + α)` (Sect. E (1.121), CMP 98 (213)–(214)) and is analytic at
  every `λ` of the ball of radius `r₀` of the covariant gauge-scaled norm. The analyticity:
  `e^{iλ}` lies in the class (`exists_isGaugeAverageClass_of_gaugeGradientLE`), the product
  `e^{iλ} u₁` too (Proposition 8, `exists_isGaugeAverageClass_mul`), its levels are
  analytic (`analyticAt_levelGaugeAverage_of_isGaugeAverageClass`) and the quotient stays where
  the logarithm is analytic ((204)).
* `exists_linearizingChange_localLog_levelGaugeAverage_mul_expGaugeC`: **Sect. E at the order of
  (1.81), a reduction**: for every continuous linear right inverse `h` of `Q′` with `‖h‖ ≤ η_h`
  (the `H′` of (1.91), bounded by `B′₀` in (1.92) from CMP 99a ref. [4]; NAMED PREMISE) and
  `4 δ η_h ≤ 1`, `δ = (C (1 + 2 g) + 2) α`, there is an analytic `D` on a ball whose radius
  depends on `g` and `η_h` only, with `F_read(λ − h D(λ)) = Q′λ` ((1.113)–(1.114)) and
  `‖D(λ)‖ ≤ 2 ‖F_read(λ) − Q′λ‖`.

**Weaker than the print, said first.** The uniform covariant gauge-scaled norm of the whole torus
in place of the level-weighted norms of (1.102); the background small through its plaquettes;
`u₁` unitary-valued with gauge gradient at most `η g` (a hypothesis, from (1.69) in the print);
the right inverse `h` and its bound are premises, not constructed; existential constants.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] in
variable (A) in
/-- **The exponential of a small generator is regular and inverted by the logarithm** (CMP 98
(176)–(177), (207)): there is `r₁ > 0`, depending on the algebra only, such that on every graph,
at every unitary background `U` and spacing `0 ≤ η ≤ 1`, a generator `ω` with `‖ω(x)‖ ≤ r` and
`‖(D_U ω)(l)‖ ≤ r η`, `0 ≤ r ≤ r₁`, gives `e^{iω}` with gauge gradient at most `η e r` and values
within `e r` of `1`, and `−i log e^{iω} = ω`. -/
theorem exists_regular_expGaugeC :
    ∃ r₁ > 0, ∀ {X : Type*} [AddCommGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A)
      (ω : X → A) (η r : ℝ), 0 ≤ η → η ≤ 1 → 0 ≤ r → r ≤ r₁ → (∀ x, ‖ω x‖ ≤ r) →
      (∀ l, ‖covariantDiffC e U ω l‖ ≤ r * η) →
      GaugeGradientLE e (Unitary.toUnits ∘ U) (expGaugeC ω) (η * (Real.exp 1 * r)) ∧
      GaugeValueLE (expGaugeC ω) (Real.exp 1 * r) ∧
      (fun x ↦ -(I • localLog ℂ A (expGaugeC ω x : A))) = ω := by
  obtain ⟨re, hre, hlogexp⟩ : ∃ re > 0, ∀ z : A, ‖z‖ < re → localLog ℂ A (exp z) = z := by
    obtain ⟨re, hre, h⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
    exact ⟨re, hre, fun z hz ↦ h z (by rwa [Metric.mem_ball, dist_zero_right])⟩
  refine ⟨min (1 / 5) (re / 2), lt_min (by norm_num) (by positivity), ?_⟩
  intro X _ e U ω η r hη0 hη1 hr0 hr hω hD
  have hr5 : 5 * r ≤ 1 := by
    have h := hr.trans (min_le_left _ _)
    linarith
  have hrre : r < re := by
    have h := hr.trans (min_le_right _ _)
    linarith
  have hgrad := gaugeGradientLE_expGauge e U hη1 hω hD
  have hle : η * (Real.exp (5 * r) * r) ≤ η * (Real.exp 1 * r) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hr5) hr0) hη0
  have hvalb : Real.exp r - 1 ≤ Real.exp 1 * r := by
    have h1 := Real.add_one_le_exp (-r)
    have h2 : Real.exp (-r) * Real.exp r = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : (-r + 1) * Real.exp r ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq h2
    have h4 : r * Real.exp r ≤ r * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hr0
    linarith
  refine ⟨fun l ↦ ⟨(hgrad l).1.trans hle, (hgrad l).2.trans hle⟩,
    (gaugeValueLE_expGauge hω).mono hvalb, ?_⟩
  funext x
  have hy : ‖I • ω x‖ < re := by
    rw [norm_I_smul]
    exact (hω x).trans_lt hrre
  rw [expGaugeC, coe_expUnit, hlogexp _ hy, smul_smul, I_mul_I, neg_one_smul, neg_neg]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the uniform covariant gauge-scaled norm of the whole torus
in place of the level-weighted norms of CMP 99a (1.102); the background small through its
plaquettes (`η² b`); `u₁` unitary-valued; existential constants.

**The print's constraint on the scaled ball, its bound** (CMP 99a (1.79), Sect. E (1.119)–(1.121),
PDF pp. 90, 96; CMP 98 (213)–(214)): for `L ≥ 2` there are `α₀, b₀, r₀ > 0` and `C ≥ 0`,
depending on `d`, `L` and the algebra only, such that for every choice of contours, every volume
with `2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every spacing `η > 0` with `L^k η ≤ 1`: if
the plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₀`), `V j` are the
averaged fields of the levels and `u₁` is unitary-valued in the class `Λ_k(U, α)` (`α ≤ α₀`),
then at every `λ` of covariant gauge-scaled norm at most `r₀`, on every level `j` and at every
site `x`, `‖F_text(λ) − (Q′_j λ)(x)‖ ≤ C ‖λ‖ (‖λ‖ + α)`,
`F_text(λ) = −i log ((R₀ e^{iλ} u₁)‾ʲ(x) ((R₀ u₁)‾ʲ(x))⁻¹)`. BINDERS: `α₀, b₀, r₀, C` before
the contours, the volume, the depth, the fields, `η`, `b`, `α`, `λ`. -/
theorem exists_norm_localLog_levelGaugeAverage_expGaugeC_mul_sub_le_of_norm_le (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ b₀ > 0, ∃ r₀ > 0, ∃ C ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
        (u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η b α : ℝ) (hη : 0 < η),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ →
        (∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j) →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        ∀ ν : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη), ‖ν‖ ≤ r₀ →
        ∀ (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)),
          ‖-(I • localLog ℂ A ((levelGaugeAverage A F L N k U
              (fun y ↦ expGaugeC (ScaledSup.toFun ν) y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) -
            finestGaugeAverageLinear F L N k V j (ScaledSup.toFun ν) x‖ ≤
            C * ‖ν‖ * (‖ν‖ + α) := by
  obtain ⟨a₀, ha₀, b₀, hb₀, α₀, hα₀, C, hC, htow⟩ :=
    exists_norm_localLog_levelGaugeAverage_mul_inv_sub_finestGaugeAverageLinear_le (ι := ι) A hL
  obtain ⟨r₁, hr₁, hreg⟩ := exists_regular_expGaugeC (ι := ι) A
  have hC0 : (0 : ℝ) ≤ C := hC
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨α₀, hα₀, b₀, hb₀, min r₁ (a₀ / Real.exp 1), lt_min hr₁ (by positivity),
    C * Real.exp 1 * Real.exp 1, by positivity, ?_⟩
  intro F hF N _ k U V u₁ η b α hη hN hσ hb0 hb hα0 hα hV hp hu₁ hcl ν hν j x
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hs0 : 0 ≤ ‖ν‖ := norm_nonneg ν
  have hsr : ‖ν‖ ≤ r₁ := hν.trans (min_le_left _ _)
  have hsa : Real.exp 1 * ‖ν‖ ≤ a₀ := by
    have h := hν.trans (min_le_right _ _)
    rw [le_div_iff₀ he0] at h
    linarith
  obtain ⟨hω, hD⟩ := (GaugeScaledNorm.norm_le_iff hs0).1 (le_refl ‖ν‖)
  obtain ⟨hgrad, hval, hgen⟩ := hreg (Pi.single · 1) U (ScaledSup.toFun ν) η ‖ν‖ hη.le hη1 hs0
    hsr hω hD
  have h := htow F hF N k U V (expGaugeC (ScaledSup.toFun ν)) u₁ η (Real.exp 1 * ‖ν‖) b α hN hη
    hσ (by positivity) hsa hb0 hb hα0 hα hV hp hgrad hval hu₁ hcl j x
  rw [hgen] at h
  have hpow : (L : ℝ) ^ (k - (j : ℕ)) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le k j)) hη.le).trans hσ
  have hαe : α ≤ Real.exp 1 * α := le_mul_of_one_le_left hα0 he1
  have heα : Real.exp 1 * ‖ν‖ + α ≤ Real.exp 1 * (‖ν‖ + α) := by linarith
  calc _ ≤ C * (Real.exp 1 * ‖ν‖) * (Real.exp 1 * ‖ν‖ + α) * ((L : ℝ) ^ (k - (j : ℕ)) * η) := h
    _ ≤ C * (Real.exp 1 * ‖ν‖) * (Real.exp 1 * ‖ν‖ + α) * 1 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ C * (Real.exp 1 * ‖ν‖) * (Real.exp 1 * (‖ν‖ + α)) * 1 := by gcongr
    _ = C * Real.exp 1 * Real.exp 1 * ‖ν‖ * (‖ν‖ + α) := by ring

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the uniform covariant gauge-scaled norm of the whole torus
in place of the level-weighted norms of CMP 99a (1.102); the background small through its
plaquettes (`η² b`); `u₁` unitary-valued; existential constants.

**The print's constraint is analytic on the scaled ball** (CMP 99a (1.79), Sect. E, PDF p. 96;
CMP 98 (166)–(167), (204), (208) and Proposition 8): for `L ≥ 2` there are `α₀, b₀, r₀ > 0`,
depending on `d`, `L` and the algebra only, such that for every choice of contours, every volume
with `2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every spacing `η > 0` with `L^k η ≤ 1`: if
the plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₀`) and `u₁` is
unitary-valued in the class `Λ_k(U, α)` (`α ≤ α₀`), then
`F_text = −i log ((R₀ e^{i·} u₁)‾ʲ(x) ((R₀ u₁)‾ʲ(x))⁻¹)` is analytic at every `λ` of covariant
gauge-scaled norm at most `r₀`, on every level `j` and at every site `x`: `e^{iλ}` lies in
the class (`exists_isGaugeAverageClass_of_gaugeGradientLE`), so does `e^{iλ} u₁` (Proposition
8, `exists_isGaugeAverageClass_mul`), its levels are analytic
(`analyticAt_levelGaugeAverage_of_isGaugeAverageClass`) and the quotient stays in the ball where
the logarithm is analytic ((204)). BINDERS: `α₀, b₀, r₀` before the contours, the volume, the
depth, the fields, `η`, `b`, `α`, `λ`. -/
theorem exists_analyticAt_localLog_levelGaugeAverage_expGaugeC_mul (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ b₀ > 0, ∃ r₀ > 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η b α : ℝ) (hη : 0 < η),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        ∀ ν : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη), ‖ν‖ ≤ r₀ →
        ∀ (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)),
          AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
            -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
              (fun y ↦ expGaugeC lam y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) (ScaledSup.toFun ν) := by
  obtain ⟨a₂, ha₂, b₂, hb₂, α₂, hα₂, C₄, hC₄, C₅, hC₅, hlev⟩ :=
    exists_levelGaugeAverage_mul_inv_le_secondOrder (ι := ι) A hL
  obtain ⟨a₃, ha₃, b₃, hb₃, K, hK, hRC⟩ :=
    exists_isGaugeAverageClass_of_gaugeGradientLE (ι := ι) A hL
  obtain ⟨c₆, hc₆, C₃, hC₃, hP8⟩ := exists_isGaugeAverageClass_mul (ι := ι) A
  obtain ⟨ρ, hρ, hlogan, -⟩ := exists_ball_localLog A
  obtain ⟨r₁, hr₁, hreg⟩ := exists_regular_expGaugeC (ι := ι) A
  have hC₅0 : (0 : ℝ) ≤ C₅ := hC₅
  have hK0 : (0 : ℝ) ≤ K := hK
  have hC₃0 : (0 : ℝ) ≤ C₃ := hC₃
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (min c₆ 1) (ρ / (2 * (3 + C₃))) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]
    exact lt_min (lt_min hc₆ one_pos) (by positivity)
  have hβc : β ≤ c₆ := by
    rw [hβ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hβ1 : β ≤ 1 := by
    rw [hβ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hβρ : β * (2 * (3 + C₃)) ≤ ρ := by
    have h : β ≤ ρ / (2 * (3 + C₃)) := by
      rw [hβ]
      exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min r₁ (min (min a₂ a₃ / Real.exp 1)
      (min (β / (2 * (K * Real.exp 1 + 1))) (ρ / (2 * ((1 + C₅) * Real.exp 1 + 1))))) :=
    ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by
    rw [hr₀]
    positivity
  refine ⟨min α₂ (β / 2), by positivity, min b₂ b₃, by positivity, r₀, hr₀0, ?_⟩
  intro F hF N _ k U u₁ η b α hη hN hσ hb0 hb hα0 hα hp hu₁ hcl ν hν j x
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hα2 : α ≤ α₂ := hα.trans (min_le_left _ _)
  have hαβ : α ≤ β / 2 := hα.trans (min_le_right _ _)
  have hb2 : b ≤ b₂ := hb.trans (min_le_left _ _)
  have hb3 : b ≤ b₃ := hb.trans (min_le_right _ _)
  have hs0 : 0 ≤ ‖ν‖ := norm_nonneg ν
  rw [hr₀] at hν
  have hsr : ‖ν‖ ≤ r₁ := hν.trans (min_le_left _ _)
  have hsa : Real.exp 1 * ‖ν‖ ≤ min a₂ a₃ := by
    have h := hν.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ he0] at h
    linarith
  have hsa₂ : Real.exp 1 * ‖ν‖ ≤ a₂ := hsa.trans (min_le_left _ _)
  have hsa₃ : Real.exp 1 * ‖ν‖ ≤ a₃ := hsa.trans (min_le_right _ _)
  have hsK : K * (Real.exp 1 * ‖ν‖) ≤ β / 2 := by
    have h := hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    have h' : 0 ≤ ‖ν‖ * 2 := by positivity
    linarith
  have hsρ : (1 + C₅) * (Real.exp 1 * ‖ν‖) ≤ ρ / 2 := by
    have h := hν.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    have h' : 0 ≤ ‖ν‖ * 2 := by positivity
    linarith
  obtain ⟨hω, hD⟩ := (GaugeScaledNorm.norm_le_iff hs0).1 (le_refl ‖ν‖)
  obtain ⟨hgrad, hval, -⟩ := hreg (Pi.single · 1) U (ScaledSup.toFun ν) η ‖ν‖ hη.le hη1 hs0
    hsr hω hD
  have ha0 : 0 ≤ Real.exp 1 * ‖ν‖ := by positivity
  have hcl1 := hRC F hF N k U (expGaugeC (ScaledSup.toFun ν)) η (Real.exp 1 * ‖ν‖) b hN hη.le
    hσ ha0 hsa₃ hb0 hb3 hp hgrad hval
  obtain ⟨αs, hαs⟩ : ∃ αs : ℝ, αs = α + K * (Real.exp 1 * ‖ν‖) := ⟨_, rfl⟩
  have hKa0 : 0 ≤ K * (Real.exp 1 * ‖ν‖) := mul_nonneg hK0 ha0
  have hαs0 : 0 ≤ αs := by
    rw [hαs]
    linarith
  have hαsβ : αs ≤ β := by
    rw [hαs]
    linarith
  have hKαs : K * (Real.exp 1 * ‖ν‖) ≤ αs := by
    rw [hαs]
    linarith
  have hααs : α ≤ αs := by
    rw [hαs]
    linarith
  have hP := (hP8 L hL F hF N k U (expGaugeC (ScaledSup.toFun ν)) u₁ αs η hαs0
    (hαsβ.trans hβc) hη.le hσ (hcl1.mono hKαs hη.le) (hcl.mono hααs hη.le)).1
  have hP' : IsGaugeAverageClass A F L N k U
      (fun y ↦ expGaugeC (ScaledSup.toFun ν) y * u₁ y) (2 * αs + C₃ * αs ^ 2) η := hP
  have hlt : 2 * αs + C₃ * αs ^ 2 < ρ := by
    have h1 : αs ^ 2 ≤ αs := by
      rw [sq]
      exact mul_le_of_le_one_right hαs0 (hαsβ.trans hβ1)
    have h2 : C₃ * αs ^ 2 ≤ C₃ * αs := mul_le_mul_of_nonneg_left h1 hC₃0
    have h3 : C₃ * αs ≤ C₃ * β := mul_le_mul_of_nonneg_left hαsβ hC₃0
    have h4 : 0 ≤ C₃ * β := mul_nonneg hC₃0 hβ0.le
    linarith
  have hwan (y : ι → ZMod (towerSize L N k)) : AnalyticAt ℂ
      (fun lam : (ι → ZMod (towerSize L N k)) → A ↦ ((expGaugeC lam y * u₁ y : Aˣ) : A))
      (ScaledSup.toFun ν) := by
    simp only [Units.val_mul]
    exact (analyticAt_expGauge (ScaledSup.toFun ν) y).mul analyticAt_const
  have hlevan := analyticAt_levelGaugeAverage_of_isGaugeAverageClass hlogan k U
    (fun (lam : (ι → ZMod (towerSize L N k)) → A) y ↦ expGaugeC lam y * u₁ y)
    (ScaledSup.toFun ν) (2 * αs + C₃ * αs ^ 2) η (by positivity) hlt hη.le hσ hP' hwan j x
  have hq : AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
      ((levelGaugeAverage A F L N k U (fun y ↦ expGaugeC lam y * u₁ y) j x *
        (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) (ScaledSup.toFun ν) := by
    simp only [Units.val_mul]
    exact hlevan.mul analyticAt_const
  have hv := ((hlev F hF N k U (expGaugeC (ScaledSup.toFun ν)) u₁ η (Real.exp 1 * ‖ν‖) b α hN
    hη.le hσ ha0 hsa₂ hb0 hb2 hα0 hα2 hp hgrad hval hu₁ hcl j).2 x).1
  have hSj : towerSpacingSum L (k - (j : ℕ)) η ≤ 1 := by
    refine (towerSpacingSum_le hL _ hη.le).trans ?_
    rw [div_le_one (by linarith)]
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le k j)) hη.le).trans
      hσ
    linarith
  have hmem : ‖((levelGaugeAverage A F L N k U
      (fun y ↦ expGaugeC (ScaledSup.toFun ν) y * u₁ y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A) - 1‖ < ρ := by
    refine hv.trans_lt ?_
    have h1 : C₅ * (Real.exp 1 * ‖ν‖) * towerSpacingSum L (k - (j : ℕ)) η ≤
        C₅ * (Real.exp 1 * ‖ν‖) :=
      mul_le_of_le_one_right (mul_nonneg hC₅0 ha0) hSj
    linarith
  have hmem' : ((levelGaugeAverage A F L N k U
      (fun y ↦ expGaugeC (ScaledSup.toFun ν) y * u₁ y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A) ∈ Metric.ball (1 : A) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hmem
  have hc := (AnalyticAt.comp_of_eq (hlogan _ hmem') hq rfl).fun_const_smul (c := I)
  exact hc.neg

variable (A) in
/-- WEAKER THAN THE PRINT, said first: a REDUCTION, whose premise is named first: the continuous
linear right inverse `h` of `Q′` with `‖h‖ ≤ η_h` (the `H′` of CMP 99a (1.91), bounded by `B′₀` in
(1.92) from CMP 99a ref. [4]); the uniform covariant gauge-scaled norm of the whole torus in place
of the level-weighted norms of (1.102); the background small through its plaquettes; `u₁`
unitary-valued with gauge gradient at most `η g` (a hypothesis; from (1.69) in the print);
existential constants.

**CMP 99a Sect. E at the composite `u₁ u′` that (1.81) reads** ((1.113)–(1.118), PDF pp. 92,
95–96, applied as on p. 92 to `Q′(u₁, λ)`): for `L ≥ 2` there are `α₀, b₀ > 0` and `C ≥ 0`,
depending on `d`, `L` and the algebra only, such that for every `g, η_h ≥ 0` there is `s > 0`,
depending on `d`, `L`, the algebra, `g` and `η_h` only, such that for every choice of contours,
every volume with `2 ((2 d + 3) L + 1) ≤ L N`, every depth `k` and every spacing `η > 0` with
`L^k η ≤ 1`: if the plaquettes of the unitary field `U` are within `η² b` of `1` (`b ≤ b₀`),
`V j` are the averaged fields of the levels, `u₁` is unitary-valued in the class `Λ_k(U, α)`
(`α ≤ α₀`) with gauge gradient at most `η g`, `Q` is `Q′` on the covariant gauge-scaled space `E`
with values in the levels (`Q μ j = Q′_j μ`), and `h` is a continuous linear right inverse of `Q`
with `‖h‖ ≤ η_h` and `4 δ η_h ≤ 1`, `δ = (C (1 + 2 g) + 2) α`, then there is `D`, analytic on
the ball of radius `s` of `E`, with `F_read(λ − h D(λ)) = Q′λ` and `‖D(λ)‖ ≤ 2 ‖F_read(λ) − Q′λ‖`
there, `F_read(λ)_j(x) = −i log ((R₀ u₁ e^{iλ})‾ʲ(x) ((R₀ u₁)‾ʲ(x))⁻¹)`. BINDERS: `α₀, b₀, C`,
then `g`, `η_h`, then `s`, before the contours, the volume, the depth and the fields. -/
theorem exists_linearizingChange_localLog_levelGaugeAverage_mul_expGaugeC (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ b₀ > 0, ∃ C ≥ 0, ∀ g ηh : ℝ, 0 ≤ g → 0 ≤ ηh → ∃ s > 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
        (u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η b α : ℝ) (hη : 0 < η),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ →
        (∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j) →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) u₁ (η * g) →
        ∀ Q : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη) →L[ℂ]
            ((j : Fin (k + 1)) → (ι → ZMod (towerSize L N j)) → A),
          (∀ μ j, Q μ j = finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ)) →
        ∀ h : ((j : Fin (k + 1)) → (ι → ZMod (towerSize L N j)) → A) →L[ℂ]
            ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη),
          (∀ w, Q (h w) = w) → ‖h‖ ≤ ηh → 4 * ((C * (1 + 2 * g) + 2) * α) * ηh ≤ 1 →
        ∃ D : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη) →
            ((j : Fin (k + 1)) → (ι → ZMod (towerSize L N j)) → A),
          AnalyticOnNhd ℂ D (Metric.ball 0 s) ∧
          ∀ μ ∈ Metric.ball (0 : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη)) s,
            (fun (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)) ↦
              -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
                (fun y ↦ u₁ y * expGaugeC (ScaledSup.toFun (μ - h (D μ))) y) j x *
                (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) = Q μ ∧
            ‖D μ‖ ≤ 2 * ‖(fun (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)) ↦
              -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
                (fun y ↦ u₁ y * expGaugeC (ScaledSup.toFun μ) y) j x *
                (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) - Q μ‖ := by
  obtain ⟨α₁, hα₁, b₁, hb₁, r₀', hr₀', C₁, hC₁, hbd1⟩ :=
    exists_norm_localLog_levelGaugeAverage_expGaugeC_mul_sub_le_of_norm_le (ι := ι) A hL
  obtain ⟨α₃, hα₃, b₃, hb₃, r₃, hr₃, han1⟩ :=
    exists_analyticAt_localLog_levelGaugeAverage_expGaugeC_mul (ι := ι) A hL
  obtain ⟨α₂, hα₂, b₂, hb₂, C, hC, hread⟩ :=
    exists_norm_fderiv_localLog_levelGaugeAverage_mul_expGaugeC_sub_le (ι := ι) A hL
  have hC₁0 : (0 : ℝ) ≤ C₁ := hC₁
  have hC0 : (0 : ℝ) ≤ C := hC
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = min r₀' r₃ := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀def]
    exact lt_min hr₀' hr₃
  refine ⟨min α₁ (min α₂ α₃), lt_min hα₁ (lt_min hα₂ hα₃), min b₁ (min b₂ b₃),
    lt_min hb₁ (lt_min hb₂ hb₃), C, hC, ?_⟩
  intro g ηh hg0 hηh0
  have hg1 : 0 < 1 + 2 * g := by linarith
  obtain ⟨ρE, hρE⟩ : ∃ ρE : ℝ, ρE = r₀ / (1 + 2 * g) := ⟨_, rfl⟩
  have hρE0 : 0 < ρE := by
    rw [hρE]
    exact div_pos hr₀ hg1
  have hρEr : (1 + 2 * g) * ρE = r₀ := by
    rw [hρE]
    field_simp
  have hαm0 : 0 < min α₁ (min α₂ α₃) := lt_min hα₁ (lt_min hα₂ hα₃)
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = ρE + C₁ * r₀ * (r₀ + min α₁ (min α₂ α₃)) + 2 * min α₁ (min α₂ α₃) * ρE := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  refine ⟨min (ρE / 4) (1 / (4 * (8 * M / ρE ^ 2) * ηh + 1)) / 2, by positivity, ?_⟩
  intro F hF N _ k U V u₁ η b α hη hN hσ hb0 hb hα0 hα hV hp hu₁ hcl hgu Q hQ h hQh hhη hδη
  have hα₁' : α ≤ α₁ := hα.trans (min_le_left _ _)
  have hα₂' : α ≤ α₂ := hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₃' : α ≤ α₃ := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb₁' : b ≤ b₁ := hb.trans (min_le_left _ _)
  have hb₂' : b ≤ b₂ := hb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃' : b ≤ b₃ := hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₀a : r₀ ≤ r₀' := by
    rw [hr₀def]
    exact min_le_left _ _
  have hr₀b : r₀ ≤ r₃ := by
    rw [hr₀def]
    exact min_le_right _ _
  -- the field of a scaled field, as a continuous linear map
  set T : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη) →L[ℂ]
      ((ι → ZMod (towerSize L N k)) → A) := ScaledSup.mkCLM
    { toFun := ScaledSup.toFun, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun a ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun y ↦
        ((GaugeScaledNorm.norm_le_iff (norm_nonneg a)).1 le_rfl).1 y) with hT
  -- `u₁` is contractive both ways
  have hu (y : ι → ZMod (towerSize L N k)) :
      ‖((u₁ y : Aˣ) : A)‖ ≤ 1 ∧ ‖(((u₁ y)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    have hinv : (((u₁ y)⁻¹ : Aˣ) : A) = star ((u₁ y : Aˣ) : A) :=
      Units.inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem (hu₁ y))
    refine ⟨norm_coe_unitary_le_one ⟨_, hu₁ y⟩, ?_⟩
    rw [hinv, norm_star]
    exact norm_coe_unitary_le_one ⟨_, hu₁ y⟩
  -- the conjugation by `u₁`
  set Ad : ((ι → ZMod (towerSize L N k)) → A) →L[ℂ] ((ι → ZMod (towerSize L N k)) → A) :=
    ContinuousLinearMap.pi fun y ↦
      (ContinuousLinearMap.mulLeftRight ℂ A ((u₁ y : Aˣ) : A) (((u₁ y)⁻¹ : Aˣ) : A)).comp
        (ContinuousLinearMap.proj y) with hAd
  have hAdapp (lam : (ι → ZMod (towerSize L N k)) → A) :
      Ad lam = fun y ↦ (u₁ y : A) * lam y * (((u₁ y)⁻¹ : Aˣ) : A) := by
    funext y
    simp only [hAd, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.mulLeftRight_apply]
  have hcomp (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j))
      (lam : (ι → ZMod (towerSize L N k)) → A) :
      -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
        (fun y ↦ u₁ y * expGaugeC lam y) j x *
        (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) =
        -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
          (fun y ↦ expGaugeC (Ad lam) y * u₁ y) j x *
          (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) := by
    rw [levelGaugeAverage_mul_expGaugeC, ← hAdapp lam]
  have hAdn (μ : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη)) :
      ‖ScaledSup.ofFun (gaugeScaling (A := A) (Pi.single · 1) U η hη)
      (Ad (ScaledSup.toFun μ))‖ ≤ (1 + 2 * g) * ‖μ‖ := by
    have hs0 : 0 ≤ ‖μ‖ := norm_nonneg μ
    obtain ⟨hω, hD⟩ := (GaugeScaledNorm.norm_le_iff hs0).1 (le_refl ‖μ‖)
    refine (GaugeScaledNorm.norm_le_iff (by positivity)).2 ⟨fun y ↦ ?_, fun l ↦ ?_⟩
    · simp only [ScaledSup.toFun_ofFun, hAdapp]
      rw [norm_units_conj_eq (hu y)]
      nlinarith [hω y]
    · simp only [ScaledSup.toFun_ofFun, hAdapp]
      refine (norm_covariantDiffC_conj_le (Pi.single · 1) U (ScaledSup.toFun μ) hu hgu
        l).trans ?_
      have h1 := hD l
      have h2 := hω (l.target (Pi.single · 1))
      have h3 : 0 ≤ η * g := mul_nonneg hη.le hg0
      nlinarith
  have hsub (μ : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη))
      (y : ι → ZMod (towerSize L N k)) :
      ‖(Ad (ScaledSup.toFun μ) - ScaledSup.toFun μ) y‖ ≤ 2 * α * ‖μ‖ := by
    have hv := hcl.values (Fin.last k) y
    rw [levelGaugeAverage_last] at hv
    have hω := ((GaugeScaledNorm.norm_le_iff (norm_nonneg μ)).1 (le_refl ‖μ‖)).1 y
    simp only [Pi.sub_apply, hAdapp]
    generalize ScaledSup.toFun μ y = a at hω ⊢
    have e : (u₁ y : A) * a * (((u₁ y)⁻¹ : Aˣ) : A) - a =
        ((u₁ y : A) - 1) * a * (((u₁ y)⁻¹ : Aˣ) : A) + a * ((((u₁ y)⁻¹ : Aˣ) : A) - 1) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e]
    calc _ ≤ ‖((u₁ y : A) - 1) * a * (((u₁ y)⁻¹ : Aˣ) : A)‖ +
          ‖a * ((((u₁ y)⁻¹ : Aˣ) : A) - 1)‖ := norm_add_le _ _
      _ ≤ ‖(u₁ y : A) - 1‖ * ‖a‖ * ‖(((u₁ y)⁻¹ : Aˣ) : A)‖ +
          ‖a‖ * ‖(((u₁ y)⁻¹ : Aˣ) : A) - 1‖ :=
          add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _)
      _ ≤ α * ‖μ‖ * 1 + ‖μ‖ * α :=
          add_le_add (mul_le_mul (mul_le_mul hv.1 hω (norm_nonneg _) hα0) (hu y).2
            (norm_nonneg _) (mul_nonneg hα0 (norm_nonneg μ)))
            (mul_le_mul hω hv.2 (norm_nonneg _) (norm_nonneg μ))
      _ = 2 * α * ‖μ‖ := by ring
  have hVu : ∀ i, i ≤ k → ∀ l, ((V i l : Aˣ) : A) ∈ unitary A := by
    intro i hi l
    have h : V i = Unitary.toUnits ∘ levelField A L N k U ⟨i, Nat.lt_succ_of_le hi⟩ :=
      hV ⟨i, Nat.lt_succ_of_le hi⟩
    rw [h, Function.comp_apply, Unitary.val_toUnits_apply]
    exact (levelField A L N k U ⟨i, Nat.lt_succ_of_le hi⟩ l).prop
  -- on the ball of radius `ρE`: analyticity and the bound
  have hrb (μ : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη)) (hμ : ‖μ‖ ≤ ρE)
      (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)) :
      AnalyticAt ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
        -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
          (fun y ↦ u₁ y * expGaugeC lam y) j x *
          (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) (ScaledSup.toFun μ) ∧
      ‖-(I • localLog ℂ A ((levelGaugeAverage A F L N k U
          (fun y ↦ u₁ y * expGaugeC (ScaledSup.toFun μ) y) j x *
          (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) -
        finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ) x‖ ≤
        C₁ * ((1 + 2 * g) * ‖μ‖) * ((1 + 2 * g) * ‖μ‖ + α) + 2 * α * ‖μ‖ := by
    have hn := hAdn μ
    have hν : ‖ScaledSup.ofFun (gaugeScaling (A := A) (Pi.single · 1) U η hη)
        (Ad (ScaledSup.toFun μ))‖ ≤ r₀ :=
      hn.trans (by rw [← hρEr]; exact mul_le_mul_of_nonneg_left hμ hg1.le)
    have han := han1 F hF N k U u₁ η b α hη hN hσ hb0 hb₃' hα0 hα₃' hp hu₁ hcl _
      (hν.trans hr₀b) j x
    have hbd := hbd1 F hF N k U V u₁ η b α hη hN hσ hb0 hb₁' hα0 hα₁' hV hp hu₁ hcl _
      (hν.trans hr₀a) j x
    have hfun : (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
        -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
          (fun y ↦ u₁ y * expGaugeC lam y) j x *
          (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) =
        (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
          -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
            (fun y ↦ expGaugeC lam y * u₁ y) j x *
            (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) ∘ Ad := by
      funext lam
      exact hcomp j x lam
    have hQd : ‖finestGaugeAverageLinear F L N k V j (Ad (ScaledSup.toFun μ)) x -
        finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ) x‖ ≤ 2 * α * ‖μ‖ := by
      have h1 :=
        norm_finestGaugeAverageLinear_apply_le hF hVu (Nat.lt_succ_iff.1 j.is_lt) (hsub μ) x
      rwa [map_sub, Pi.sub_apply] at h1
    have key : ∀ a : A, ‖a - finestGaugeAverageLinear F L N k V j (Ad (ScaledSup.toFun μ)) x‖ ≤
        C₁ * ‖ScaledSup.ofFun (gaugeScaling (A := A) (Pi.single · 1) U η hη)
          (Ad (ScaledSup.toFun μ))‖ * (‖ScaledSup.ofFun (gaugeScaling (A := A)
            (Pi.single · 1) U η hη) (Ad (ScaledSup.toFun μ))‖ + α) →
        ‖a - finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ) x‖ ≤
          C₁ * ((1 + 2 * g) * ‖μ‖) * ((1 + 2 * g) * ‖μ‖ + α) + 2 * α * ‖μ‖ := by
      intro a ha
      calc _ ≤ ‖a - finestGaugeAverageLinear F L N k V j (Ad (ScaledSup.toFun μ)) x‖ +
            ‖finestGaugeAverageLinear F L N k V j (Ad (ScaledSup.toFun μ)) x -
              finestGaugeAverageLinear F L N k V j (ScaledSup.toFun μ) x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add ha hQd
        _ ≤ _ := by gcongr
    refine ⟨?_, ?_⟩
    · rw [hfun]
      have hc := AnalyticAt.comp_of_eq han (Ad.analyticAt (ScaledSup.toFun μ)) rfl
      exact hc
    · rw [hcomp j x]
      exact key _ hbd
  -- the constraint function on `E`
  set FE : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη) →
      ((j : Fin (k + 1)) → (ι → ZMod (towerSize L N j)) → A) := fun μ j x ↦
    -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
      (fun y ↦ u₁ y * expGaugeC (ScaledSup.toFun μ) y) j x *
      (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) with hFE
  have hFan : AnalyticOnNhd ℂ FE (Metric.ball 0 ρE) := fun μ hμ ↦
    AnalyticAt.pi fun j ↦ AnalyticAt.pi fun x ↦ by
      have hc := AnalyticAt.comp_of_eq (hrb μ (mem_ball_zero_iff.1 hμ).le j x).1
        (T.analyticAt μ) rfl
      exact hc
  have hMb : ∀ z ∈ Metric.ball (0 : ScaledSup (gaugeScaling (A := A) (Pi.single · 1) U η hη)) ρE,
      ‖FE z‖ ≤ M := by
    intro z hz
    have hz' : ‖z‖ ≤ ρE := (mem_ball_zero_iff.1 hz).le
    have hz1 : (1 + 2 * g) * ‖z‖ ≤ r₀ := by
      rw [← hρEr]
      exact mul_le_mul_of_nonneg_left hz' hg1.le
    have hαm : α ≤ min α₁ (min α₂ α₃) := hα
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun j ↦ (pi_norm_le_iff_of_nonneg hM0).2 fun x ↦ ?_
    have hb := (hrb z hz' j x).2
    have hq := norm_finestGaugeAverageLinear_apply_le hF hVu (Nat.lt_succ_iff.1 j.is_lt)
      (fun y ↦ ((GaugeScaledNorm.norm_le_iff (norm_nonneg z)).1 le_rfl).1 y) x
    have h1 : C₁ * ((1 + 2 * g) * ‖z‖) * ((1 + 2 * g) * ‖z‖ + α) ≤
        C₁ * r₀ * (r₀ + min α₁ (min α₂ α₃)) := by gcongr
    have h2 : 2 * α * ‖z‖ ≤ 2 * min α₁ (min α₂ α₃) * ρE := by gcongr
    have h3 := norm_add_le (FE z j x - finestGaugeAverageLinear F L N k V j (ScaledSup.toFun z) x)
      (finestGaugeAverageLinear F L N k V j (ScaledSup.toFun z) x)
    rw [sub_add_cancel] at h3
    rw [hM]
    linarith
  have hF0 : FE 0 = 0 := by
    funext j x
    exact (hread F hF N k U V u₁ η b α g hη hN hσ hb0 hb₂' hα0 hα₂' hg0 hV hp hu₁ hcl hgu
      j x).2.1
  have hFEd : HasFDerivAt FE (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun x ↦
      (fderiv ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
        -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
          (fun y ↦ u₁ y * expGaugeC lam y) j x *
          (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0).comp T) 0 := by
    refine hasFDerivAt_pi.2 fun j ↦ hasFDerivAt_pi.2 fun x ↦ ?_
    have h0 : HasFDerivAt (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
          -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
            (fun y ↦ u₁ y * expGaugeC lam y) j x *
            (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)))
        (fderiv ℂ (fun lam : (ι → ZMod (towerSize L N k)) → A ↦
          -(I • localLog ℂ A ((levelGaugeAverage A F L N k U
            (fun y ↦ u₁ y * expGaugeC lam y) j x *
            (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A))) 0) (T 0) := by
      rw [map_zero]
      exact (hread F hF N k U V u₁ η b α g hη hN hσ hb0 hb₂' hα0 hα₂' hg0 hV hp hu₁ hcl hgu
        j x).1.differentiableAt.hasFDerivAt
    exact h0.comp 0 T.hasFDerivAt
  have hδ : ‖fderiv ℂ FE 0 - Q‖ ≤ (C * (1 + 2 * g) + 2) * α := by
    rw [hFEd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun μ ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
    have hb := (hread F hF N k U V u₁ η b α g hη hN hσ hb0 hb₂' hα0 hα₂' hg0 hV hp hu₁ hcl hgu
      j x).2.2 μ
    simp only [_root_.sub_apply, Pi.sub_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, hQ]
    exact hb
  obtain ⟨D, hDan, hD, -, -⟩ :=
    exists_linearizingChange_of_norm_fderiv_sub_le Q h hQh hρE0 hFan hMb hF0 hhη hδ hδη
  exact ⟨D, hDan, fun μ hμ ↦ ⟨(hD μ hμ).1, (hD μ hμ).2.2.1⟩⟩

end LatticeGauge
